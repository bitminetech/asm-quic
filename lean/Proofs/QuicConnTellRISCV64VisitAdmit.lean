import Proofs.QuicConnTellRISCV64AtVisit

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (offset_in)
variable {z : VisitLinks .linuxRV} {prior : List Nat} {x : Stream} {xs : List Stream}
    {q : Request} {c : Cursor} {tx : Nat → List Nat} {m : Bytes} {slots : List (Nat × Address)}


theorem AtVisit.liftFrame (k : AtVisit a s) {t : RAMMachine} {send : List Nat}
    (f : StreamTell.RISCV64.PlatformFrame (visitInput a z s prior x xs send) t) :
    PlatformFrame a t :=
  ⟨fun r h => (k.frame.platform.regs r h).trans (f.regs r h),
   fun i h => (k.frame.ram i h).trans (f.ram i (.inl h)),
   fun i h => f.retains i (k.frame.retains i h)⟩

theorem Loaded.visitApart (e : Loaded l a) {v : Address} {n i : Nat}
    (g : StreamTell.Registered.Geometry .linuxRV (z.args a.b a.calls prior x xs))
    (hit : StreamTell.RISCV64.canWrite (z.args a.b a.calls prior x xs) v n) (hi : i < n) :
    ¬ visitFootprint a (a.physical (v+BitVec.ofNat 64 i)).toNat := by
  have parent : canWrite a.b v n := ⟨hit.1,hit.2.1,e.geometry.visitWrite hit.2.2⟩
  rintro (conflict|⟨u,addr,arg⟩)
  · exact e.writesApart _ _ parent i hi conflict
  · have eq := e.writeInjective _ u _ parent i hi (BitVec.eq_of_toNat_eq addr)
    subst u
    exact (g.protectedRead (r := (z.args a.b a.calls prior x xs).args) (by simp) arg).notWritable
      (g.writeByte hit.2.2 hi)

theorem AtVisit.admit (k : AtVisit a s) (e : Loaded l a) (image : VisitImage a z)
    (src : Walking a.b (bytes a s) q c prior (x::xs) tx) (stage : Staged .linuxRV a.b (bytes a s) q c x) :
    StreamTell.RISCV64.Loaded (a.calls (visitSite .linuxRV)) (visitInput a z s prior x xs (tx x.index)) := by
  have g := e.geometry
  have ret := e.located.visitPC e.link e.incoming.1 g
  have place := image.span.location e.located (prior := prior) (x := x) (xs := xs)
  have geo := src.visitGeometry g image.span ret
  let b := z.args a.b a.calls prior x xs
  have read {v : Address} {n : Nat} (h : StreamTell.RISCV64.canRead b v n) : canRead a.b v n :=
    ⟨h.1,h.2.1,g.visitRead (z := z) (calls := a.calls) (prior := prior) (x := x) (xs := xs) h.2.2⟩
  have write {v : Address} {n : Nat} (h : StreamTell.RISCV64.canWrite b v n) : canWrite a.b v n :=
    ⟨h.1,h.2.1,g.visitWrite (z := z) (calls := a.calls) (prior := prior) (x := x) (xs := xs) h.2.2⟩
  refine {
    caller := rfl
    link := image.span.linked
    located := place
    geometry := geo
    pc := k.pc
    stack := k.sp
    returning := k.link
    arenaArg := k.arena
    requestArg := k.request
    freedArg := k.freed
    actionsArg := k.actions
    fields := ⟨stage.input src.pending src.valid⟩
    registers := fun r h => k.frame.present r h (e.registers r h)
    incoming := k.binding e
    aligned := image.aligned
    returnAligned := ?_
    wrapper := ?_
    executable := image.executable
    readable := fun _ h => e.readable _ (g.visitReadable (z := z) (calls := a.calls)
      (prior := prior) (x := x) (xs := xs) h)
    protectedCode := ?_
    live := fun t f => e.live _ (k.liftFrame f)
    translation := fun t f => e.translation _ (fun r h => (k.frame.platform.regs r h).trans (f r h))
    writeInjective := fun v u n h => e.writeInjective v u n (write h)
    writeLinear := fun v n h => e.writeLinear v n (write h)
    writesApart := fun _ _ h _ hi => e.visitApart geo h hi
    reads := fun t f _ _ h => e.reads _ (k.liftFrame f) _ _ (read h)
    stores := fun t f _ _ h => e.stores _ (k.liftFrame f) _ _ (write h)
    words := fun t f _ h => e.words _ (k.liftFrame f) _ (write h)
    byteStores := fun t f _ h => e.byteStores _ (k.liftFrame f) _ (write h)
    wrapperFetch := fun t f => image.fetch t (k.liftFrame f)
  }
  · change Sail.BitVec.access (visitReturn a.calls) 0 = 0#1
    rw [visitReturn,continuation,e.located.call e.link e.incoming.1]
    exact addEven _ _ e.aligned (by decide +kernel)
  · intro i hi
    have mem := offset_in image.span.valid (a := a.b.child .streamTell)
      (w := (StreamTell.Registered.fetchImage .linuxRV).length)
      ⟨Nat.le_refl _,Nat.le_refl _⟩ hi
    have eq := k.frame.ram _ (image.protectedCode _ mem)
    exact (congrArg (fun n => n.getD 0) eq.symm).trans (image.wrapper i hi)
  · rintro v (code|arg)
    · exact .inl (image.protectedCode _ code)
    · exact .inr ⟨v,rfl,arg⟩

end Quic.ConnTell.RISCV64
