import StreamDisclosure.Files
namespace StreamDisclosure.Files
open StreamCursor StreamLine StreamBudget StreamController

variable {i : Image} {e : Engine} {p : Policy} {b : Nat} {xs bs : Bytes} {cs : List Pulse}
  {f : Binding} {obs : List (Option (Nat × Use))} {pre post : List Event}
  {op : Op} {n : Nat}

theorem at_use (v : checked i = true) (rep : Representable p) (word : b < 2^64)
    (accept : matchesFiles f (session i e p b xs cs).events obs = true)
    (split : (session i e p b xs cs).events = pre ++ .commit n op bs :: post) :
    f.input ≠ f.output ∧ Permitted p (view pre) op ∧ Transfer op bs ∧
    Ordered (cursor pre) (.commit n op bs) ∧
    Physical ((ports pre).memory xs) (.commit n op bs) ∧
    obs[pre.length]? = some (some (n,effect f (view pre) op bs)) := by
  obtain ⟨secure,faith⟩ := full v rep word e xs cs
  obtain ⟨⟨ok,size⟩,order⟩ := secure _ _ _ split
  obtain ⟨pair,rfl⟩ := exact.mp accept
  rw [split] at faith ⊢
  have early := physical_prefix faith (List.prefix_append ..)
  have map := (cursors (d:={}) (source:=xs) ⟨Nat.zero_le _,rfl⟩ early).2
  refine ⟨pair,ok,size,order,?_,at_index f {} pre _ post⟩
  rw [ports,map]
  exact current faith

theorem read_at {id cap} (v : checked i = true) (rep : Representable p) (word : b < 2^64)
    (accept : matchesFiles f (session i e p b xs cs).events obs = true)
    (split : (session i e p b xs cs).events = pre ++ .commit n (.read id cap) bs :: post) :
    p.readGrant = some id ∧ (view pre).life = .both ∧ 0 < cap ∧
      bs.length ≤ cap ∧ bs <+: xs.drop (ports pre).rd ∧
      (bs = [] → xs.drop (ports pre).rd = []) ∧
      obs[pre.length]? = some (some (n,.read f.input (view pre).received.length cap bs)) := by
  obtain ⟨_,⟨_,both,grant,_,pos,_⟩,size,_,⟨part,eof⟩,eq⟩ := at_use v rep word accept split
  exact ⟨grant,both,pos,size,part,eof,eq⟩

theorem write_at {id buf} (v : checked i = true) (rep : Representable p) (word : b < 2^64)
    (accept : matchesFiles f (session i e p b xs cs).events obs = true)
    (split : (session i e p b xs cs).events = pre ++ .commit n (.write id buf) bs :: post) :
    p.writeGrant = some id ∧ (view pre).life = .both ∧ bs ≠ [] ∧ bs <+: buf ∧
      (view pre).written ++ buf = through (view pre).received ∧
      obs[pre.length]? = some (some (n,.write f.output (view pre).written.length bs)) := by
  obtain ⟨_,⟨_,both,grant,_,_,line⟩,⟨pos,part⟩,_,_,eq⟩ := at_use v rep word accept split
  exact ⟨grant,both,pos,part,line,eq⟩

theorem close_at {id} (v : checked i = true) (rep : Representable p) (word : b < 2^64)
    (accept : matchesFiles f (session i e p b xs cs).events obs = true)
    (split : (session i e p b xs cs).events = pre ++ .commit n (.close id) bs :: post) :
    Complete (view pre) ∧ bs = [] ∧
      (((view pre).life = .both ∧ p.readGrant = some id ∧
          obs[pre.length]? = some (some (n,.close f.input (view pre).received.length))) ∨
        ((view pre).life = .output ∧ p.writeGrant = some id ∧
          obs[pre.length]? = some (some (n,.close f.output (view pre).written.length)))) := by
  obtain ⟨_,⟨_,ok,which⟩,empty,_,_,eq⟩ := at_use v rep word accept split
  refine ⟨ok,empty,?_⟩
  rcases which with ⟨life,g⟩|⟨life,g⟩
  · exact Or.inl ⟨life,g,by simpa [effect,life] using eq⟩
  exact Or.inr ⟨life,g,by simpa [effect,life] using eq⟩

end StreamDisclosure.Files
