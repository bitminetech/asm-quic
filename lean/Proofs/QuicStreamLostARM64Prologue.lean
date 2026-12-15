import Proofs.QuicStreamLostARM64Ready
namespace Quic.StreamLoss.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

theorem offPlus (x : Address) (i j : Nat) : Offset (Offset x i) j = Offset x (i+j) := by
  simp only [Offset,BitVec.ofNat_add,BitVec.add_assoc]

open Quic.HeapAlloc.ARM64 (addCarry)

def save (c : Call os) (s : State) (j : Nat) :=
  s.setMem (s.mem.write64 (savedAt c.d j) (savedValue c.s j))

theorem saveOne {j : Nat} (h : View c c.d.m j s) (fr : Frame c s) (hj : j < 12) :
    View c c.d.m (j+1) (save c s j) ∧ Frame c (save c s j) := by
  have lt : j < saveCount os.profile := by cases os <;> exact hj
  constructor
  · change MemoryView _ _ _ _ (bytes (s.mem.write64 _ _))
    rw [putView _ _ _ (savedFits c.d lt)]
    exact h.save lt
  · have safe : inside (frame c.d.b) (savedAt c.d j) 8 := by
      rw [saveAddr];exact onStack c (by omega) (by decide)
    exact fr.extend (Quic.StreamDropRx.ARM64.MemoryFrame.word
      (allowed := (ARM64.frame c.d.b).Contains) s.mem _ _
      (fun _ hit => HeapAlloc.Registered.offset_in
        (by rw [← frameIs os];exact frameValid c.d) safe hit)) (fun _ hit => .inr hit)

structure Saving (c : Call os) (j pc : Nat) (s : State) : Prop where
  view : View c c.d.m j s
  frame : Frame c s
  live : s.status = .Running
  sp : s.sp = fp c.d.b
  pcAt : s.pc = address c.d.b.entry pc

theorem savePair (j pc : Nat) (a b : BitVec 5) (h : Saving c j pc s)
    (hj : j+1 < 12) (hi : pc < words.length)
    (dec : instruction pc = .stp .W64 (.gpr a) (.gpr b) (.Offset .sp (BitVec.ofNat 64 (8*j))))
    (lo : reg s a = savedValue c.s j) (up : reg s b = savedValue c.s (j+1)) :
    let t := (save c (save c s j) (j+1)).advancePC
    Route c s [cpu c.d.key pc (some (.write,Offset (fp c.d.b) (8*j),16))] t ∧
    Saving c (j+2) (pc+1) t := by
  obtain ⟨v,f⟩ := saveOne h.view h.frame (by omega)
  obtain ⟨vv,ff⟩ := saveOne v f hj
  have addr : s.sp + BitVec.ofNat 64 (8*j) = savedAt c.d j := by rw [h.sp,saveAddr];rfl
  have addr' : s.sp + BitVec.ofNat 64 (8*j) + 8 = savedAt c.d (j+1) := by
    rw [addr,saveAddr,saveAddr,Nat.mul_add,Nat.mul_one];exact offPlus _ _ 8
  have w (i : Nat) (lt : i < 12) : s.mem.canWrite (savedAt c.d i) 8 = true :=
    h.frame.permits.stackWrite _ _ (by rw [saveAddr];exact onStack c (by omega) (by decide))
  refine ⟨tick hi h.pcAt h.live h.frame.permits.caller dec ?_
    (.inr (onStack c (by omega) (by decide))) ?_,vv,ff,h.live,h.sp,?_⟩
  · change Event.caller s.pc (some (.write,s.sp + BitVec.ofNat 64 (8*j),16)) = _
    rw [h.pcAt,h.sp];rfl
  · change (if !s.spAligned then _ else _) = _
    rw [show s.spAligned = true by
      apply Quic.DerSigGet.ARM64.spAlignedOf
      rw [h.sp,show fp c.d.b = (c.d.b.stack os.profile).base by rw [stackFrame];rfl,stackAlign,profileStack]]
    change (if !(s.mem.canWrite (s.sp + BitVec.ofNat 64 (8*j)) 8 &&
      s.mem.canWrite (s.sp + BitVec.ofNat 64 (8*j) + 8) 8) then _ else _) = _
    rw [show s.mem.canWrite (s.sp + BitVec.ofNat 64 (8*j)) 8 = true by rw [addr];exact w j (by omega),
      show s.mem.canWrite (s.sp + BitVec.ofNat 64 (8*j) + 8) 8 = true by rw [addr'];exact w _ hj]
    change (s.setMem ((s.mem.write64 (s.sp + BitVec.ofNat 64 (8*j)) (reg s a)).write64 (s.sp + BitVec.ofNat 64 (8*j) + 8) (reg s b))).advancePC = _
    rw [addr',addr,lo,up];rfl
  · change s.pc+4 = _
    rw [h.pcAt,nextAddress]

def stacked (c : Call os) :=
  ((save c (save c c.s 0) 1).writeReg64 .sp (fp c.d.b)).advancePC

theorem stackFirst (c : Call os) :
    Route c c.s [cpu c.d.key 0 (some (.write,fp c.d.b,16))] (stacked c) ∧
      Saving c 2 1 (stacked c) := by
  have view : View c c.d.m 0 c.s := MemoryView.init c.data
  have frame : Frame c c.s := ⟨fun _ _ _ => rfl,fun _ => rfl,fun _ _ p => p⟩
  obtain ⟨v,f⟩ := saveOne view frame (by decide)
  obtain ⟨vv,ff⟩ := saveOne v f (by decide)
  have pc : c.s.pc = address c.d.b.entry 0 := by rw [c.pc];simp [address]
  have align : c.s.spAligned = true := by
    apply Quic.DerSigGet.ARM64.spAlignedOf
    rw [c.sp,c.d.valid.aligned.2.2,profileStack]
  have base : c.s.sp + (-128#64) = fp c.d.b := by rw [c.sp,← BitVec.sub_eq_add_neg];rfl
  have fst : savedAt c.d 0 = fp c.d.b := by rw [saveAddr];simp [Offset]
  have snd : savedAt c.d 1 = fp c.d.b + 8 := by rw [saveAddr];rfl
  have permission (i : Nat) (hi : i+8 ≤ 128) :=
    c.grants.stackWrite _ _ (onStack c hi (by decide))
  have lo := permission 0 (by decide)
  have hi := permission 8 (by decide)
  simp [Offset] at lo
  change c.s.mem.canWrite (fp c.d.b+8) 8 = true at hi
  have fit := onStack c (i := 0) (w := 16) (by decide) (by decide)
  simp [Offset] at fit
  refine ⟨tick (i := 0) (op := .stp .W64 (.gpr 29) .lr (.PreIndex .sp (-128)))
    (by decide) pc c.live c.grants.caller (by decide +kernel) ?_ (.inr fit) ?_,vv,ff,c.live,rfl,?_⟩
  · change Event.caller c.s.pc (some (.write,c.s.sp + (-128#64),16)) = _
    rw [base,pc];rfl
  · change (if !c.s.spAligned then _ else _) = _
    rw [align]
    change (if !(c.s.mem.canWrite (c.s.sp + (-128#64)) 8 && c.s.mem.canWrite (c.s.sp + (-128#64) + 8) 8) then _ else _) = _
    rw [base,lo,hi]
    change (((c.s.setMem ((c.s.mem.write64 (c.s.sp + -128#64) (reg c.s 29)).write64 (c.s.sp + -128#64 + 8) (reg c.s 30))).writeReg64 .sp (c.s.sp + -128#64)).advancePC) = _
    unfold stacked save
    rw [base,fst,snd];rfl
  · change c.s.pc+4 = _
    rw [pc,nextAddress]

theorem prologue (c : Call os) :
    ∃ s, At c c.d.m 7 s ∧ reg s 0 = c.d.b.state ∧ reg s 1 = c.d.b.request ∧
      Route c c.s (pushedEvents c.d.key) s := by
  obtain ⟨p0,h0⟩ := stackFirst c
  let a := stacked c
  let b := (set a 29 (fp c.d.b)).advancePC
  have p1 : Route c a [cpu c.d.key 1 none] b := by
    refine tick (i := 1) (op := .addSubImm .W64 .ADD (.gpr 29) .sp 0 false)
      (by decide) h0.pcAt h0.live h0.frame.permits.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller (stacked c).pc none = _
      rw [h0.pcAt];rfl
    · change (set a 29 (AddWithCarry64 a.sp 0 false).1).advancePC = _
      rw [addCarry,show a.sp + 0 = a.sp by bv_omega];rfl
  have h1 : Saving c 2 2 b := by
    refine ⟨h0.view,h0.frame,h0.live,h0.sp,?_⟩
    change (stacked c).pc+4 = _
    rw [h0.pcAt,nextAddress]
  obtain ⟨p2,h2⟩ := savePair 2 2 19 20 h1 (by decide) (by decide) (by decide +kernel) rfl rfl
  obtain ⟨p3,h3⟩ := savePair 4 3 21 22 h2 (by decide) (by decide) (by decide +kernel) rfl rfl
  obtain ⟨p4,h4⟩ := savePair 6 4 23 24 h3 (by decide) (by decide) (by decide +kernel) rfl rfl
  obtain ⟨p5,h5⟩ := savePair 8 5 25 26 h4 (by decide) (by decide) (by decide +kernel) rfl rfl
  obtain ⟨p6,h6⟩ := savePair 10 6 27 28 h5 (by decide) (by decide) (by decide +kernel) rfl rfl
  have path := p0.cons (p1.cons (p2.cons (p3.cons (p4.cons (p5.cons p6)))))
  exact ⟨_,⟨⟨h6.view,h6.frame.permits,h6.frame,h6.live,h6.sp,rfl,⟨rfl,rfl⟩⟩,h6.pcAt⟩,c.state,c.input,path⟩

end Quic.StreamLoss.ARM64
