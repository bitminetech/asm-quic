import Proofs.QuicStreamLostX86_64Mark
namespace Quic.StreamLoss.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

theorem compareZero {j i n : Nat} {x a : Val} (b : GPR) (offVal : Val)
    (h : At c c.d.m j s) (hi : i < encodings.length) (loc : off ⟨i,hi⟩ = j)
    (dec : inst ⟨i,hi⟩ = ⟨.bin .cmp .q (.mem {base := some b,disp := offVal}) (.imm 0),n⟩)
    (address : s.regs.get b + offVal = a) (v : WordAt c.d (bytes s.mem) a x) :
    let t := {s with flags := Flags.sub .q x 0 s.flags,rip := Offset c.d.b.entry (j+n)}
    Route c s [cpu c.d.key j n (some (a,8)) none] t ∧ At c c.d.m (j+n) t := by
  subst j
  refine ⟨tick hi h.2 h.1.live h.1.code.caller dec ?_ ?_ ?_,
    ⟨h.1.view,h.1.code,h.1.frame,h.1.live,h.1.sp,h.1.ambient⟩,rfl⟩
  · simp [observe,Ea.addr,Ea.offset,h.2,address];rfl
  · exact ⟨fun _ z => by cases z;exact v.grant.imp_right Or.inl,fun _ z => by cases z⟩
  · have full (w : Val) : w &&& 18446744073709551615#64 = w := BitVec.and_allOnes
    have inc : s.rip + BitVec.ofNat 64 n = Offset c.d.b.entry (off ⟨i,hi⟩+n) := by
      rw [h.2];exact offPlus _ _ n
    simp [step,Cpu.stopped,h.1.live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.readMem,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Ea.addr,Ea.offset,Value.trunc,Size.mask,
      full,inc,address,WordAt.read v]

theorem retryBlock (h : At c c.d.m 35 s) (g : Inputs c s)
    (req : s.regs.rsi = c.d.b.request) (live : c.d.key.reset = false) :
    ∃ t, At c c.d.marked 60 t ∧ Inputs c t ∧ Route c s (retryEvents c.d.key) t := by
  obtain ⟨p,hp⟩ := compareZero (i := 13) (n := 5) .rsi 16 h (by decide) rfl rfl
    (by change s.regs.rsi+16 = _;rw [req];rfl) h.1.view.fin
  obtain ⟨q,hq⟩ := shortJump (yes := 60) .e 18 (c.d.q.fin = 0) hp 14
    (by decide) rfl rfl (by unfold Offset;bv_omega) (by decide) (cmpFlag _ _ _)
  unfold retryEvents
  by_cases z : c.d.q.fin = 0
  · have eq : c.d.marked = c.d.m := by simp [Data.marked,StreamLost.mark,StreamLost.retryFin,z]
    rw [if_pos z] at hq q
    rw [if_pos (show c.d.key.q.fin = 0 from z)]
    rw [← eq] at hq
    exact ⟨_,hq,(by exact ⟨g.state,g.first,g.stop,g.zero⟩),p.cons q⟩
  rw [if_neg z] at hq q
  rw [if_neg (show c.d.key.q.fin ≠ 0 from z)]
  obtain ⟨r,hr⟩ := compareZero (i := 15) (n := 8) .rbp 200 hq (by decide) rfl rfl
    (by change s.regs.rbp+200 = _;rw [g.state];rfl) hq.1.view.acks
  have bit (f : Flags) : Cc.eval .s (Flags.sub .q c.d.s.acks 0 f) = true ↔
      c.d.key.finAcked = true := by
    have full (w : Val) : w &&& 18446744073709551615#64 = w := BitVec.and_allOnes
    simp [Cc.eval,Flags.sub,Flags.subResult,Flags.fromResult,Value.msb,Value.trunc,
      Size.mask,Size.bits,full,Data.key] <;> rfl
  obtain ⟨w,hw⟩ := shortJump (yes := 60) .s 8 (c.d.key.finAcked = true) hr 16
    (by decide) rfl rfl (by unfold Offset;bv_omega) (by decide) (bit _)
  cases ack : c.d.key.finAcked with
  | true =>
    have eq : c.d.marked = c.d.m := by
      have yes : c.d.s.acks.getLsbD 63 = true := ack
      simp only [Data.marked,StreamLost.mark,StreamLost.retryFin,yes,Bool.not_true,Bool.and_false,Bool.false_eq_true,if_false]
    rw [ack] at hw w
    rw [← eq] at hw
    exact ⟨_,hw,(by exact ⟨g.state,g.first,g.stop,g.zero⟩),p.cons (q.cons (r.cons w))⟩
  | false =>
    rw [ack] at hw w
    have retry : c.d.key.retry = true := by
      have nz : c.d.key.q.fin ≠ 0 := z
      unfold Public.retry
      rw [live,ack,show (c.d.key.q.fin != 0) = true from bne_iff_ne.mpr nz]
      rfl
    obtain ⟨_,a,b,path⟩ := markBlock hw ⟨g.state,g.first,g.stop,g.zero⟩ retry
    exact ⟨_,a,b,p.cons (q.cons (r.cons (w.cons path)))⟩

end Quic.StreamLoss.X86_64
