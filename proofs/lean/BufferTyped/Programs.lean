import BufferTyped.Blocks
import BufferCore.Profile

namespace BufferTyped
open BufferCore

-- Name tokens in typed.rs order. They are deliberately distinct from
-- the layout chosen for intermediate results by the compiler.
namespace Id
def ptr := 0
def len := 1
def out := 2
def i := 3
def src := 4
def b := 5
def bins := 6
def zero := 7
def slot := 8
def c0 := 9
def c1 := 10
def c2 := 11
def c3 := 12
def outI := 13
def byte := 14
def count := 15
def k := 16
end Id

open Id
open Expr (var lit bin)

def inc (x : Nat) : Action := .write .set x (bin .add (var x) (lit 1))
def init (x : Nat) : Action := .write .mut x (lit 0)
def result : Body := .ret [] (bin .add (bin .mul (var out) (lit 4294967296)) (var len))

def mapLoop (inner : Body) : Body :=
  .loop [.alloc out (var len),init i] (bin .lt (var i) (var len)) inner result

def backwards : Body :=
  let fromEnd := bin .sub (bin .sub (bin .add (var ptr) (var len)) (lit 1)) (var i)
  mapLoop (.stop [.write .bind src fromEnd,.load b (var src),
    .store (bin .add (var out) (var i)) (var b),inc i])

def uppercase : Body :=
  let dest := bin .add (var out) (var i)
  let keep := Body.stop [.store dest (var b)]
  let change := Body.stop [.store dest (bin .sub (var b) (lit 32))]
  mapLoop (.branch [.load b (bin .add (var ptr) (var i))] (bin .ge (var b) (lit 97))
    (.branch [] (bin .le (var b) (lit 122)) change keep (.stop []))
    keep (.stop [inc i]))

def addr (offset : Word) : Expr :=
  if offset = 0 then var slot else bin .add (var slot) (lit offset)

def slotFor (x : Nat) : Action :=
  .write .bind slot (bin .add (var bins) (bin .mul (var x) (lit 4)))

def bump (x : Nat) (offset : Word) : Action :=
  .store (addr offset) (bin .add (var x) (lit 1))

def carry (before : List Action) (x : Nat) (offset : Word) (overflow rest : Body) : Body :=
  .branch before (bin .lt (var x) (lit 255)) (.stop [bump x offset]) overflow rest

def countBody : Body :=
  let top := Body.stop [.store (addr 2) (lit 0),.load c3 (addr 3),bump c3 3]
  let third := carry [.store (addr 1) (lit 0),.load c2 (addr 2)] c2 2 top (.stop [])
  let second := carry [.store (addr 0) (lit 0),.load c1 (addr 1)] c1 1 third (.stop [])
  carry [.load b (bin .add (var ptr) (var i)),slotFor b,.load c0 (addr 0)]
    c0 0 second (.stop [inc i])

def emitBody : Body :=
  let term := fun x n => bin .mul (var x) (lit n)
  let total := bin .add (bin .add (bin .add (var c0) (term c1 256))
    (term c2 65536)) (term c3 16777216)
  .loop [slotFor byte,.load c0 (addr 0),.load c1 (addr 1),.load c2 (addr 2),
      .load c3 (addr 3),.write .bind count total,init k]
    (bin .lt (var k) (var count))
    (.stop [.store (bin .add (var out) (var outI)) (var byte),inc outI,inc k])
    (.stop [inc byte])

def byteSort : Body :=
  .loop [.alloc bins (lit 1024),init zero] (bin .lt (var zero) (lit 1024))
    (.stop [.store (bin .add (var bins) (var zero)) (lit 0),inc zero])
    (.loop [init i] (bin .lt (var i) (var len)) countBody
      (.loop [.alloc out (var len),init outI,init byte] (bin .lt (var byte) (lit 256))
        emitBody result))

def source : Tool → Body
  | .reverse => backwards
  | .upper => uppercase
  | .sort => byteSort

theorem scopes (t : Tool) : wellScoped (source t) = true := by cases t <;> decide +kernel

end BufferTyped
