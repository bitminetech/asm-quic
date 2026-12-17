import Proofs.QuicStreamNewMemory

namespace Quic.StreamNew.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event inside)
open Quic.StreamFree.Registered (submem subvalid subinside)

open Quic.StreamDropRx (readLE_agree)
open Quic.StreamFree.Registered (wordAt)

variable {prof : Profile} {p : Buffers} {mem m t : Bytes} {l : Layout} {v w x : Address}
  {pick : Option Nat}


def allocOff : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 59
  | .linuxRV => 56
  | _ => 68

def resume (prof : Profile) (p : Buffers) (off : Nat) :=
  p.entry + BitVec.ofNat 64 (off + prof.callLength)

def key (prof : Profile) (p : Buffers) (l : Layout) (pick : Option Nat) :
    AllocSlot.Registered.Public :=
  ⟨p.allocEntry, ptr p l.base.table, ptr p 936, inCell prof p, outCell prof p, p.stackBase prof,
    resume prof p (allocOff prof), l.count, StreamAt.stride, pick⟩

theorem Geometry.tableAddress (g : Geometry prof p) (room : Room p l) :
    (ptr p l.base.table).toNat = p.state.toNat + l.base.table :=
  g.address (n := 1) room.table (by decide)

theorem Geometry.tableInside (g : Geometry prof p) (room : Room p l) :
    inside p.stateRegion (ptr p l.base.table) (l.count * StreamAt.stride) := by
  change p.state.toNat ≤ _ ∧ _ ≤ p.state.toNat + p.extent
  rw [g.tableAddress room]
  have := room.extent
  omega

theorem View.tableRead (h : View p mem m) (g : Geometry prof p) (room : Room p l)
    {off k : Nat} (fit : off + k ≤ l.count * StreamAt.stride) :
    AllocSlot.readLE (AllocSlot.Registered.tableBytes mem (ptr p l.base.table).toNat) off k =
    readLE (table l m) off k := by
  rw [g.tableAddress room]
  apply readLE_agree
  intro i hi
  have := room.extent
  simp only [AllocSlot.Registered.tableBytes,table,Nat.add_assoc]
  exact h _ (by omega)

theorem View.choice (h : View p mem m) (g : Geometry prof p) (room : Room p l) :
    AllocSlot.select (AllocSlot.Registered.tableBytes mem (ptr p l.base.table).toNat)
      l.count StreamAt.stride = selected l m := by
  let t := AllocSlot.Registered.tableBytes mem (ptr p l.base.table).toNat
  have agree (xs : List Nat) (valid : ∀ i ∈ xs, i < l.count) :
      xs.find? (AllocSlot.available t StreamAt.stride) =
      xs.find? (AllocSlot.available (table l m) StreamAt.stride) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      have v := valid i List.mem_cons_self
      have eq : AllocSlot.available t StreamAt.stride i =
          AllocSlot.available (table l m) StreamAt.stride i := by
        unfold AllocSlot.available
        apply congrArg (· == 0)
        exact h.tableRead g room (by unfold StreamAt.stride; omega)
      simp only [List.find?_cons, eq, ih (fun j hj => valid j (List.mem_cons_of_mem _ hj))]
  exact congrArg (Option.map (· * StreamAt.stride))
    (agree (List.range l.count) (fun _ h => List.mem_range.mp h))

theorem View.allocKey (h : View p mem m) (g : Geometry prof p) (room : Room p l)
    (head : StreamFree.Header l.base m) (stride : readLE mem (inCell prof p).toNat 8 = 352) :
    AllocSlot.Registered.publicKey p.allocEntry (ptr p l.base.table) (ptr p 936)
      (inCell prof p) (outCell prof p) (p.stackBase prof) (resume prof p (allocOff prof)) mem =
    key prof p l (selected l m) := by
  have count : AllocSlot.readLE mem (ptr p 936).toNat 8 = l.count :=
    (h.readN g (d := 936) (k := 8) room.metadata (by decide)).trans head.streamCount
  change AllocSlot.readLE mem (inCell prof p).toNat 8 = StreamAt.stride at stride
  unfold AllocSlot.Registered.publicKey
  simp only [count, stride, h.choice g room]
  rfl

end Quic.StreamNew.Registered
