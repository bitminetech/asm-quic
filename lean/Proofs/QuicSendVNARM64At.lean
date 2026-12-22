import Proofs.QuicSendVNARM64Ready
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

structure At (base : Address) (s t : State) (off : Nat) (before : View := s.mem.read8) : Prop where
  pc : t.pc = offset base off
  live : t.status = .Running
  sp : t.sp = stack s
  header : reg t 20 = reg s 0
  size : reg t 21 = BitVec.ofNat 64 (packetSize (data s).d (data s).s)
  event : reg t 23 = reg s 23
  scratch : reg t 28 = reg s 28
  node : reg t 27 = reg s 27
  ready : Ready s t.mem before

theorem Stable.stackRead (h : Stable s m) (e : Entry os base s) (fit : i+8 ≤ 144) :
    m.canRead (offset (stack s) i) 8 = true := by
  rw [show offset (stack s) i = offset (s.sp-768) (624+i) by
    simp only [offset,stack,BitVec.ofNat_add,← BitVec.add_assoc]
    congr 1;bv_omega]
  exact h.keep.readable _ _ (e.stackRead _ _ (by omega))

theorem Ready.permit {before : View} (h : Ready s m before) (e : Entry os base s) (fit : i+k ≤ (data s).size) :
    m.canWrite (offset (data s).slot i) k = true := by
  have room : (data s).used + (data s).size ≤ (data s).extent := h.slot.fit
  rw [Quic.MessageHash.ARM64.writable h.stable.keep,Slot.atList]
  exact e.listWrite _ _ (by omega)

theorem Ready.spill {before : View} (h : Ready s m before) (e : Entry os base s) (lo : 96 ≤ i) (hi : i+8 ≤ 144) (v : Address) :
    Ready s (m.write64 (offset (stack s) i) v) before := by
  have sep (a : Address) (ha : stackFree s a ∨ s.sp.toNat-144 ≤ a.toNat ∧ a.toNat < s.sp.toNat-48) :
      (m.write64 (offset (stack s) i) v).cells a = m.cells a := by
    apply write64_outside
    intro j hj eq
    rw [show offset (stack s) i + BitVec.ofNat 64 j = offset (stack s) (i+j) from plus _ _ _] at eq
    have := congrArg BitVec.toNat eq
    rw [slotNat e (by omega)] at this
    have := e.room
    unfold stackFree at ha
    omega
  refine ⟨⟨store64 h.stable.keep,?_⟩,h.slot,h.reserved.keep h.slot ?_⟩
  · intro a ha
    exact (sep a (Or.imp_left (fun h => h.1) ha)).trans (h.stable.frame _ ha)
  · intro a ha
    simp only [Memory.read8,sep a (.inl ha)]

def checkLog (base : Address) : List Event := [⟨base+84,4,[]⟩]

theorem proceed (e : Entry os base s) (h : Prepared base s t) (r : Returned base s u)
    (done : Quic.Action.Registered.Completed (keyAt base s) 1 t.mem.read8 u.mem.read8)
    (fit : (keyAt base s).fits) :
    ∃ v, Path base u (checkLog base) v ∧ At base s v 88 ∧
      v.mem.read64 (stack s+128) = BitVec.ofNat 64 (data s).used := by
  obtain ⟨rd,amount⟩ := ready e h r done fit
  have ok : (keyAt base s).commit 1 = some ⟨(data s).count+(data s).size,(data s).used,⟨1,(data s).size⟩⟩ :=
    Quic.Action.append_eq_some fit
  have status : reg u 0 = 0 := by rw [r.status,ok];rfl
  have p := one (s:=u) (k:=21) (r.stable.code e) (by decide) r.pc r.live dec21 (op21_eq _ _)
  have step : op21 u = {u with pc := base+88} := by
    unfold op21
    rw [status,if_neg (by decide),r.pc,BitVec.add_assoc];rfl
  rw [step] at p
  exact ⟨_,p,⟨rfl,r.live,r.sp,r.header,r.size,r.event,r.scratch,r.node,rd⟩,amount⟩

end Quic.SendVN.ARM64
