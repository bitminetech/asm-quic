import Proofs.QuicShellNowARM64Head

namespace Quic.ShellNow.ARM64
open Quic.Baseline
open Quic.Winsock (plus reads)
open Quic.Winsock.ARM64 (observe words Executable reg Preserved ABI)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .windowsArm} {p : Key} {s t u : State} {es : List Event}


theorem buffer_nat (q : Query) (g : Geometry .arm p) :
    (buffer q p).toNat = (p.frame .arm).toNat + (if q = .counter then 0 else 8) := by
  have lo := g.low
  have fn := g.frame_nat
  have bound := p.sp.isLt
  simp only [frameSize] at lo fn
  cases q
  · rfl
  · change (p.frame .arm + 8).toNat = (p.frame .arm).toNat + 8
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
    · rfl
    · change (p.frame .arm).toNat + 8 < 2^64
      omega

theorem untouched {q : Query} {c : Address} (reply : Reply q p u c t)
    (g : Geometry .arm p) (loc : Address) (fit : inside (p.stack .arm) loc 8)
    (gap : (buffer q p).toNat + 8 ≤ loc.toNat ∨
      (p.frame .arm).toNat + 0 ≤ loc.toNat ∧ loc.toNat + 8 ≤ (buffer q p).toNat) :
    t.mem.read64 loc = u.mem.read64 loc := by
  have scope : MemoryFrame (area q p) u.mem t.mem :=
    ⟨reply.outside,fun v => congrFun reply.perm v,reply.readable⟩
  apply MemoryFrame.read64 scope
  intro i hi h
  have valid : (Region.mk loc 8).Valid := by
    have ub := fit.2
    have lim := g.stackValid
    unfold Region.Valid at *
    simp only
    omega
  have eq : (loc + BitVec.ofNat 64 i).toNat = loc.toNat + i :=
    offset_nat valid (d := i) (w := 1) hi (by decide)
  have bn := buffer_nat q g
  rcases h.2 with low | ⟨lb,ub⟩
  · split at bn <;> omega
  · simp only at lb ub
    omega

theorem ticksHeld (g : Geometry .arm p) {c : Address}
    (reply : Reply .frequency p u c t) :
    t.mem.read64 (buffer .counter p) = u.mem.read64 (buffer .counter p) := by
  refine untouched reply g _ (bufferRoom _ g) (.inr ?_)
  rw [buffer_nat _ g,buffer_nat _ g]
  simp

theorem spilled (e : Loaded l p s) :
    (op0 s).mem.read64 (p.sp-16) = reg s 29 ∧
    (op0 s).mem.read64 (p.sp-16+8) = p.ret := by
  simp only [op0,e.sp,e.ret]
  rw [Quic.StreamCredit.ARM64.read64_write64_other,
     Quic.StreamCredit.ARM64.read64_write64,Quic.StreamCredit.ARM64.read64_write64]
  · exact ⟨rfl,rfl⟩
  · intro i hi j hj
    bv_omega

theorem reloadGrants (e : Loaded l p s) (fr : Frame p s.mem t.mem) (sp : t.sp = p.sp-16) :
    t.spAligned = true ∧ t.mem.canRead t.sp 8 = true ∧ t.mem.canRead (t.sp+8) 8 = true := by
  obtain ⟨lo,hi⟩ := spillRooms e.geometry
  refine ⟨Quic.StreamAdvance.ARM64.spAligned_of_mod _ ?_,?_⟩
  · have align : p.sp.toNat % 16 = 0 := e.geometry.align
    have low := e.geometry.low
    have bound : 16 ≤ frameSize .arm := by decide
    rw [sp,show (p.sp-16).toNat = p.sp.toNat-16 from Quic.Winsock.sub_fit p.sp (d := 16) (by omega)]
    omega
  · rw [sp];exact ⟨fr.readable _ _ (e.stackRead _ _ lo),fr.readable _ _ (e.stackRead _ _ hi)⟩


theorem savedWords (e : Loaded l p s) {ticks freq : Address} {v w : State}
    (first : Reply .counter p (counterEntry s) ticks v)
    (second : Reply .frequency p (frequencyEntry v) freq w) :
    w.mem.read64 (p.frame .arm+16) = p.output ∧
    w.mem.read64 (p.sp-16) = reg s 29 ∧ w.mem.read64 (p.sp-16+8) = p.ret := by
  have g := e.geometry
  have lo := g.low
  have fn : (p.frame .arm).toNat = p.sp.toNat - 48 := g.frame_nat
  change 48 + _ + _ ≤ _ at lo
  have saved (a : Address) (fit : inside (p.stack .arm) a 8)
      (high : (p.frame .arm).toNat + 16 ≤ a.toNat) :
      w.mem.read64 a = (counterEntry s).mem.read64 a := by
    have same : (frequencyEntry v).mem = v.mem := rfl
    rw [untouched second g a fit (.inl (by rw [buffer_nat _ g];simp;omega)),same,
      untouched first g a fit (.inl (by rw [buffer_nat _ g];simp;omega))]
  obtain ⟨l1,l2⟩ := spillRooms g
  have fp : (p.sp-16).toNat = p.sp.toNat-16 :=
    Quic.Winsock.sub_fit p.sp (d := 16) (by omega)
  have lr : (p.sp-16+8).toNat = p.sp.toNat-8 := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
    · change (p.sp-16).toNat+8 = _;omega
    · change (p.sp-16).toNat+8 < 2^64;omega
  have fa : (p.frame .arm+16).toNat = (p.frame .arm).toNat+16 := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
    · rfl
    · change (p.frame .arm).toNat+16 < 2^64;omega
  have loc : s.sp-16-32 = p.frame .arm := by rw [e.sp];change p.sp-16-32 = p.sp-48;bv_omega
  have ptr : (op2 (op1 (op0 s))).regs.read 0 = p.output := e.output
  have store : (counterEntry s).mem = (op0 s).mem.write64 (p.frame .arm+16) p.output := by
    change (op0 s).mem.write64 (s.sp-16-32+16) ((op2 (op1 (op0 s))).regs.read 0) = _
    rw [loc,ptr]
  rw [saved (p.frame .arm+16) (g.room 16 8 (by decide) (by decide)) (by rw [fa];exact Nat.le_refl _),
      saved _ l1 (by omega),saved _ l2 (by omega),store,
      Quic.StreamCredit.ARM64.read64_write64]
  obtain ⟨fp0,lr0⟩ := spilled e
  refine ⟨rfl,?_,?_⟩
  · rw [Quic.StreamCredit.ARM64.read64_write64_other,fp0]
    intro i hi j hj
    change p.sp-16+_ ≠ p.sp-48+16+_
    bv_omega
  · rw [Quic.StreamCredit.ARM64.read64_write64_other,lr0]
    intro i hi j hj
    change p.sp-16+8+_ ≠ p.sp-48+16+_
    bv_omega

end Quic.ShellNow.ARM64
