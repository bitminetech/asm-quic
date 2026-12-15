import Expected.QuicHistoryReserveGeometry

namespace Quic.HistoryReserve.Registered
open Quic.HeapAlloc
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load Profile)

structure Buffers where
  entry : Address
  allocator : Address
  release : Address
  state : Address
  request : Address
  sp : Address
  ret : Address
  extent : Nat
  deriving DecidableEq

def stackLimit : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 136
  | .linuxRV => 144
  | _ => 128

def frameSize (p : Profile) := stackLimit p - p.stack
def Buffers.ram (b : Buffers) : Region := ⟨b.state,b.extent⟩
def Buffers.input (b : Buffers) : Region := ⟨b.request,16⟩
def Buffers.stack (b : Buffers) (p : Profile) : Region :=
  ⟨b.sp - BitVec.ofNat 64 (frameSize p),stackLimit p⟩
def Buffers.frame (b : Buffers) (p : Profile) : Region :=
  ⟨(b.stack p).base,frameSize p⟩
def Buffers.code (b : Buffers) (p : Profile) : Region := ⟨b.entry,(text p).length⟩

structure Public where
  b : Buffers
  g : Geometry
  top : Nat
  blocks : List Block
  lists : Nat → List Nat

def publicKey (b : Buffers) (l : Layout a) : Public :=
  ⟨b,geometry l,l.resources.heap.top,l.resources.heap.blocks,l.resources.heap.freeList⟩

def Public.bytes (k : Public) := 24*(k.g.slots+k.g.count)
def Public.pick (k : Public) : Option (Nat × Nat × Nat) := do
  let want ← requestedOrder k.bytes
  let order ← orders.find? fun j =>
    want ≤ j ∧ blockBytes j ≤ blockBytes k.top ∧ link (k.lists j).head? ≠ noBlock
  pure (want, order, link (k.lists order).head?)

def Public.alloc (k : Public) (p : HeapAlloc.Registered.Buffers) : HeapAlloc.Registered.Public :=
  ⟨p,k.bytes,k.g.heap.start,blockBytes k.top,orders.map (fun j => link (k.lists j).head?),
    k.pick.map fun (_,j,_) => link (k.lists j)[1]?⟩

def Public.partition (k : Public) (base want order : Nat) : List Block :=
  ⟨base,want,false⟩ :: (((List.range (order-want)).map fun i =>
    (⟨base+blockBytes (i+want),i+want,true⟩ : Block)) ++ k.blocks.erase ⟨base,order,true⟩)

def Public.afterLists (k : Public) (base want order j : Nat) : List Nat :=
  if j = order then (k.lists j).tail
  else if want ≤ j ∧ j < order then [base+blockBytes j]
  else k.lists j

def Public.free (k : Public) (p : HeapFree.Registered.Buffers) (base want order : Nat) :
    HeapFree.Registered.Public :=
  ⟨p,k.g.old,k.g.heap.start,k.top,(· ∈ k.partition base want order),k.afterLists base want order⟩

end Quic.HistoryReserve.Registered
