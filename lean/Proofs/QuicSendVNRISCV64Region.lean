import Proofs.QuicSendVNRISCV64Route
import Proofs.QuicRandomRISCV64Equal
noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}

theorem Draw.sp (h : Draw p base s t) : stackPointer t = stack s := by
  have eq : t.regs.get? .x2 = some (stack s) := h.held.sp
  simp [stackPointer,eq]

theorem Draw.link (h : Draw p base s t) : link t = base+188 := by simp [Quic.TlsHash.RISCV64.link,h.ret]

theorem Draw.node (h : Draw p base s t) : Quic.Random.RISCV64.node t = (pointers s).node := by
  have eq : t.regs.get? .x25 = some (pointers s).node := h.held.node
  simp [Quic.Random.RISCV64.node,eq]

theorem Draw.key (h : Draw p base s t) : Quic.Random.RISCV64.key t = (pointers s).node+224 := by
  rw [Quic.Random.RISCV64.key,h.node]

theorem Draw.counter (h : Draw p base s t) : Quic.Random.RISCV64.counter t = (pointers s).node+256 := by
  rw [Quic.Random.RISCV64.counter,h.key,BitVec.add_assoc];rfl

theorem Draw.count (h : Draw p base s t) : Quic.Random.RISCV64.request t = 1 := by
  have eq : t.regs.get? .x11 = some 1 := h.len
  simp [Quic.Random.RISCV64.request,eq]

theorem Draw.size (h : Draw p base s t) : Quic.Random.RISCV64.size t = 1 := by
  rw [Quic.Random.RISCV64.size,h.count];rfl

theorem Draw.dst (h : Draw p base s t) : Quic.Random.RISCV64.dst t = (data p s).slot+64 := by
  have eq : t.regs.get? .x10 = some ((data p s).slot+64) := h.arg
  simp [Quic.Random.RISCV64.dst,eq]

theorem Draw.stackEq (h : Draw p base s t) : Quic.Random.RISCV64.stack t = stack s-224 := by
  rw [Quic.Random.RISCV64.stack,h.sp]

theorem Draw.innerEq (h : Draw p base s t) : Quic.Random.RISCV64.stack t-480 = stack s-704 := by
  rw [h.stackEq,BitVec.sub_sub];rfl

theorem Draw.digest (h : Draw p base s t) : Quic.Random.RISCV64.digestPtr t = stack s-224+176 := by
  rw [Quic.Random.RISCV64.digestPtr,h.stackEq]

theorem subOwn (fit : i+n ≤ k) (h : owns p (offset a i) n j) : owns p a k j := by
  obtain ⟨x,hx,eq⟩ := h
  exact ⟨i+x,by omega,(congrArg (fun b => (p.physical b).toNat) (plus a i x).symm).trans eq⟩

theorem Draw.outer (h : Draw p base s t) (owned : Quic.Random.RISCV64.outer p t i) :
    owns p (stack s-704) 704 i := by
  have eq : Quic.Random.RISCV64.stack t = offset (stack s-704) 480 := by
    rw [h.stackEq,offset];bv_omega
  unfold Quic.Random.RISCV64.outer at owned
  rw [eq] at owned
  exact subOwn (by decide) owned

theorem Draw.inner (h : Draw p base s t) (owned : Quic.Random.RISCV64.inner p t i) :
    owns p (stack s-704) 704 i := by
  rcases owned with inner | digest
  · rw [h.innerEq] at inner
    exact subOwn (i:=0) (n:=480) (by decide) (by simp [offset];exact inner)
  · exact h.outer (subOwn (i:=176) (n:=32) (by decide) digest)

theorem Draw.target (h : Draw p base s t) (e : Entry p base s perm)
    (owned : owns p (Quic.Random.RISCV64.dst t) (Quic.Random.RISCV64.size t) i) :
    owns p (data p s).actions (data p s).extent i := by
  rw [h.dst,h.size] at owned
  have sl := e.geometry.slot h.reserved.room
  have fit : (data p s).used+(data p s).size ≤ (data p s).extent := sl.fit
  have low := sl.low
  exact subOwn fit (subOwn (i:=64) (n:=1) (by omega) owned)

theorem Draw.scope (h : Draw p base s t) (e : Entry p base s perm)
    (owned : Quic.Random.RISCV64.writes p t i) : writes p s i := by
  rcases owned with outer | inner | ctr | dst
  · exact .inr (.inl (h.outer outer))
  · exact .inr (.inl (h.inner inner))
  · rw [h.counter] at ctr
    exact .inr (.inr (.inl ctr))
  · exact .inr (.inr (.inr (h.target e dst)))

theorem Draw.lift (h : Draw p base s t) (e : Entry p base s perm)
    (f : Frame t u (Quic.Random.RISCV64.writes p t)) : Frame s u (writes p s) :=
  frame_trans h.frame ⟨f.1,fun _ out => f.2 _ (fun hit => out (h.scope e hit))⟩

end Quic.SendVN.RISCV64
