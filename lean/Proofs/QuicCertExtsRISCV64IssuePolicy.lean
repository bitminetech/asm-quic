import Proofs.QuicCertExtsRISCV64Fill

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}



variable {d : Target} {i start : Nat} {critical : Bool}
variable {x y z : UInt8}

def issuePolicyLog (b : Buffers)  : List Event :=
  [⟨b.entry + 530,2,[]⟩,
   ⟨b.entry + 532,4,[]⟩,
   ⟨b.entry + 534,2,[]⟩,
   ⟨b.entry + 536,4,[]⟩]

theorem issuePolicyScope (e : Loaded load a) :
    Scoped .linuxRV a.b (issuePolicyLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 530) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 532) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 534) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 536) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem issuePolicy (e : Loaded load a) (c : ForPolicy a s 530 d i)
    (data : PolicyData .linuxRV a.b (bytes a s) x y z) :
    ∃ t, Runs a (issuePolicyLog a.b) s t ∧ Framed a t ∧ Bank a (bytes a t) ∧ Kept s t ∧
      PolicyStaged a t [x,y,z] ∧ ChangedWithin (workStart .linuxRV a.b) ((a.b.stage .linuxRV).toNat)
        (bytes a s) (bytes a t) := by
  have g := e.geometry
  have h := c.ready.active
  have fit := subvalid g.stack (g.slotInside (off := 72) (n := 8) (by decide) (by decide)).2
  have p184 : At (a := a) load s 530 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have sp0 : HasWord s 2 (frameBase a.b) := h.stack
  obtain ⟨r184,q0⟩ := one_addi e p184 (by decide) (src := 2) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp0 176 rfl
  rw [show frameBase a.b + sign_extend (m := 64) (176 : BitVec 12) = a.b.slot .linuxRV 64 from slotAt a.b 64] at q0 r184
  let u185 := regStep load.actualEntry 530 s 10 (a.b.slot .linuxRV 64)
  have p185 : At (a := a) load u185 532 := q0
  have sp1 : HasWord u185 2 (frameBase a.b) := (h.stack).regKeep (by decide)
  obtain ⟨r185,q1⟩ := one_addi e p185 (by decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp1 184 rfl
  rw [show frameBase a.b + sign_extend (m := 64) (184 : BitVec 12) = a.b.slot .linuxRV 72 from slotAt a.b 72] at q1 r185
  let u186 := regStep load.actualEntry 532 u185 11 (a.b.slot .linuxRV 72)
  have p186 : At (a := a) load u186 534 := q1
  have sp2 : HasWord u186 2 (frameBase a.b) := ((h.stack).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r186,q2⟩ := one_addi e p186 (by decide) (src := 2) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp2 192 rfl
  rw [show frameBase a.b + sign_extend (m := 64) (192 : BitVec 12) = a.b.slot .linuxRV 80 from slotAt a.b 80] at q2 r186
  let u187 := regStep load.actualEntry 534 u186 12 (a.b.slot .linuxRV 80)
  have p187 : At (a := a) load u187 536 := q2

  have target : (buffers a).entry + BitVec.ofNat 64 536 +
      sign_extend (m := 64) (-616#21) = a.b.policyEntry := by
    rw [e.link.policyTarget,BitVec.add_assoc];rfl
  obtain ⟨r187,pc,frame,link⟩ := one_call e p187 (by decide) rfl (-616) rfl _ target
    (e.aligned (a.b.policy .linuxRV) (by simp [Buffers.images]))
  let t := callStep load.actualEntry 536 a.b.policyEntry u187
  have after : Framed a t := h.frame.mem frame rfl
  have kept : Kept s t := by
    constructor <;> intro value hz <;> exact
      (((hz.regKeep (dst := 10) (by decide)).regKeep (dst := 11) (by decide)).regKeep
        (dst := 12) (by decide)).callKeep (by decide)
  have first : HasWord u185 10 (a.b.slot .linuxRV 64) := word_set (validReg _ (by decide)) _
  have second : HasWord u186 11 (a.b.slot .linuxRV 72) := word_set (validReg _ (by decide)) _
  have third : HasWord u187 12 (a.b.slot .linuxRV 80) := word_set (validReg _ (by decide)) _
  have span : HasWord t 10 (a.b.slot .linuxRV 64) :=
    ((first.regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  have cnt : HasWord t 11 (a.b.slot .linuxRV 72) := (second.regKeep (by decide)).callKeep (by decide)
  have dst : HasWord t 12 (a.b.slot .linuxRV 80) := third.callKeep (by decide)
  have vals : PolicyData .linuxRV a.b (bytes a t) x y z := data
  refine ⟨t,?_,after,h.bank,kept,⟨pc,?_,link,frame.platform,span,cnt,dst,?_,?_⟩,ChangedWithin.refl _ _ _⟩
  · have path := r184.append (r185.append (r186.append r187))
    simp only [observe,e.width,List.cons_append,List.nil_append] at path
    unfold issuePolicyLog;rw [e.link.current];exact path
  · have eq : a.b.childSP .linuxRV = frameBase a.b := by
      simp [Buffers.childSP,Quic.Put24.Contract.Profile.stack,frame_eq]
    rw [eq];exact kept.sp _ h.stack
  · change (mappedBytes (mapping a t) (a.b.slot .linuxRV 72) 8).toNat = _
    rw [mappedWord fit (m := bytes a t) rfl,vals.count];rfl
  · apply vals.slice
    intro v
    simp [bytes,mappedBytesView,mappedRead,v.isLt]

end Quic.CertExts.RISCV64
