import HttpExchange.Return

namespace HttpExchange
open HttpWatch HttpHost

def Possible (j : Job) (n : Nat) (qs : List Request) :=
  ∀ (i : Nat) q, qs[i]? = some q →
    j.parser.parse q.url.absolute = some q.url ∧ j.peer (n+i) q ≠ .pending

def liftOne (j : Job) (fmt : Format) (n : Nat) (e : Event) : List Action :=
  .signal e :: match report e with
  | none => []
  | some q => [.bindTarget n q] ++
      (if fmt n q = [] then [] else [.transmit n (fmt n q),.receipt n (fmt n q)]) ++
      [.settle n (j.peer n q)]

def advance (n : Nat) (e : Event) := if (report e).isSome then n+1 else n

def full (j : Job) (fmt : Format) : Nat → List Event → List Action
  | _,[] => []
  | n,e::es => liftOne j fmt n e ++ full j fmt (advance n e) es

theorem erased (j fmt n es) : (full j fmt n es).filterMap erase = es := by
  induction es generalizing n with
  | nil => rfl
  | cons e es ih =>
    rw [full,List.filterMap_append,ih,liftOne]
    cases report e with
    | none => rfl
    | some q => by_cases h : fmt n q = [] <;> simp [h,erase]

theorem start {j fmt i q flag closed}
    (len : List.length closed = i)
    (parse : j.parser.parse q.url.absolute = some q.url)
    (finished : j.peer i q ≠ .pending) :
    let e := Event.worker (.attempt q) flag
    ∃ next, scan j fmt ⟨closed,none⟩ (liftOne j fmt i e) = some ⟨next,none⟩ ∧
      next.length = i+1 := by
  intro e
  have endOk : ∀ bs, lastAllowed j ⟨i,q,some q,bs,bs⟩ (j.peer i q) = true := by
    intro bs; cases h : j.peer i q <;> simp_all [lastAllowed]
  by_cases empty : fmt i q = []
  · simp [e,liftOne,report,empty,scan,Tape.step,request,Tape.active,len,guard,parse,endOk]
  · simp [e,liftOne,report,empty,scan,Tape.step,request,Tape.active,len,guard,parse,endOk]

theorem lifted {j fmt n es closed} (len : List.length closed = n)
    (possible : Possible j n (es.filterMap report)) :
    ∃ next, scan j fmt ⟨closed,none⟩ (full j fmt n es) = some ⟨next,none⟩ := by
  induction es generalizing n closed with
  | nil => exact ⟨_,rfl⟩
  | cons e es ih =>
    rw [full,join]
    cases eq : report e with
    | none =>
      simp [eq] at possible
      have first : scan j fmt ⟨closed,none⟩ (liftOne j fmt n e) = some ⟨closed,none⟩ := by
        cases e with
        | worker task flag =>
          simp [report] at eq
          simp [liftOne,report,eq,scan,Tape.step]
        | _ => rfl
      rw [first,Option.bind_some,advance,eq]
      exact ih len possible
    | some q =>
      simp [eq] at possible
      have first := possible 0 q rfl
      have later : Possible j (n+1) (es.filterMap report) := by
        intro k a h
        rw [show n+1+k = n+(k+1) by omega]
        exact possible (k+1) a h
      obtain ⟨flag,rfl⟩ : ∃ flag, e = .worker (.attempt q) flag := by
        cases e with
        | worker task flag => cases task <;> simp [report,request] at eq;exact ⟨_,by rw [eq]⟩
        | _ => contradiction
      obtain ⟨next,h,k⟩ := start (fmt:=fmt) (flag:=flag) len first.1 first.2
      rw [h,Option.bind_some]
      exact ih k later

theorem route_possible {j : Job} {bs n q qs}
    (route : Route j.parser j.grants j.peer bs n q qs)
    (canonical : ∀ a ∈ qs, j.parser.parse a.url.absolute = some a.url) :
    Possible j n qs := by
  induction route with
  | last resp _ _ =>
    intro i a eq
    cases i with
    | zero => cases eq;exact ⟨canonical _ (by simp),by simp [resp]⟩
    | succ k => contradiction
  | @more i a s text b r tail resp _ _ _ _ _ _ _ _ _ ih =>
    intro k x eq
    cases k with
    | zero => cases eq;exact ⟨canonical _ (by simp),by simp [resp]⟩
    | succ k =>
      rw [show i+k.succ = i+1+k by omega]
      exact ih (fun z h => canonical z (List.mem_cons_of_mem _ h)) k x eq

end HttpExchange
