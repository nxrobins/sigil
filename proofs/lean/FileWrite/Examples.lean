import FileWrite.Contract

namespace FileWrite.Sample

def root : Path := [[111,117,116]]
def target : Object := ⟨root ++ [[100,97,116,97]],7⟩
def other : Object := ⟨target.path,8⟩
def name : Bytes := [111,117,116,47,100,97,116,97]
def file : World := ⟨fun _ => .found target,fun _ => .createdOrTruncated target⟩
def sample : Input := ⟨List.replicate 1024 0,name,[0,255,10],[]⟩
def old : Files := fun _ => some [42]

theorem valid : sample.valid := by
  simp [Input.valid,Input.mem,sample,name,-List.reduceReplicate]

theorem stable : Stable (sample.request [] [root]) file := by
  rintro o xs actual ⟨s,_,eq,_⟩ hit
  exact (Opened.createdOrTruncated.inj hit).symm.trans (Lookup.found.inj eq)

theorem nonempty :
    ∃ j, invoke template sample [] [root] file [.quota 0,.interrupted] =
      some ⟨j,0,sample.mem,sample.bump⟩ ∧ observed old j target = some [0,255,10] := by
  have q : Progressing [.quota 0,.interrupted] := by simp [Progressing]
  obtain ⟨j,hr,postEq⟩ := required_guest (reads:=[]) (roots:=[root]) (w:=file)
    valid (by decide) (s:="out/data") (o:=target) (by decide +kernel)
    rfl ⟨root,by simp,_,rfl⟩ rfl q old
  exact ⟨j,hr,by rw [postEq]; rw [replaceAt,if_pos rfl]; rfl⟩

def tiny (roots : List Path) : Request :=
  ⟨⟨some (name ++ [0,255,10]),true,⟨0,8⟩,⟨8,3⟩⟩,[root],roots⟩
def test (ts : List Turn) := history (tiny [root]) file ts
def part := test [.interrupted,.quota 0,.failed]

theorem partial_delivery :
    observed old part target = some [0] ∧ replies part = [-500] ∧
    exits 3 part = [(-500,0)] ∧ observed old (test [.zero]) target = some [] := by
  decide +kernel

theorem changed_object :
    ¬ Stable (tiny [root]) {file with openUnix := fun _ => .createdOrTruncated other} := by
  intro stableId
  have bad : other = target := stableId target [0,255,10] other
    ⟨"out/data",rfl,rfl,root,by simp [tiny],_,rfl⟩ rfl
  contradiction

theorem read_does_not_write :
    history (tiny []) file [] = (checked "out/data" target false).map Entry.mediate ++
      [.refused .denied true] := by decide +kernel

theorem pending :
    run target (next [0,255,10]) [.offer target [0,255,10]] = some (.pending [0,255,10]) ∧
    run target (next [0,255,10]) [.offer target [0,255,10],.commit target [0]] =
      some (.ready [255,10]) := by decide +kernel

def rejects (es : List Event) := (run target (next [1,2]) es).isNone
def ask : Event := .offer target [1,2]

theorem malformed :
    rejects [.commit target [1]] ∧ rejects [ask,.reply 0] ∧
    rejects [ask,.commit other [1]] ∧ rejects [ask,.commit target []] ∧
    rejects [ask,.commit target [2]] ∧ rejects [ask,.commit target [1,2,3]] ∧
    rejects [ask,.commit target [1],.drop target] ∧
    rejects [ask,.commit target [1],ask] ∧ rejects [ask,.interrupted,.commit target [1]] ∧
    rejects [ask,.failed,.drop target,.reply 0] ∧
    rejects [ask,.commit target [1,2],.drop target,.reply 0,ask] := by decide +kernel

theorem competing_errors :
    window 8 8 ⟨-1,9⟩ = .error .bounds ∧ window 8 8 ⟨8,9⟩ = .error .tooLarge ∧
    window 8 8 ⟨8,0⟩ = .ok (8,0) ∧ window 8 8 ⟨9,0⟩ = .error .bounds ∧
    window pathCap pathCap ⟨0,65536⟩ = .ok (0,pathCap) ∧
    window bodyCap bodyCap ⟨0,5242880⟩ = .ok (0,bodyCap) ∧
    decode ⟨some [255],true,⟨0,1⟩,⟨0,5242881⟩⟩ = .error .utf8 ∧
    decode ⟨none,true,⟨0,1⟩,⟨0,0⟩⟩ = .error .exports ∧
    decode ⟨some [],false,⟨0,1⟩,⟨0,0⟩⟩ = .error .exports := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end FileWrite.Sample
