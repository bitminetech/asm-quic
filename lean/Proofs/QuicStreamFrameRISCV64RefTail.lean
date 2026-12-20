import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64RefLog

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {fit : representable a.b.q}

theorem writeRefTail (e : Loaded l a) (w : RefHead l a fit s) :
    ∃ t, Path engine .linuxRV a.b (refTailLog a.b) s t ∧ BeforeAdd l a fit t := by
  have h := w.exitAt
  have g := e.geometry
  have st0 := w.stage
  have p0 := h.pc
  have src0 : HasWord s 20 a.b.request := w.request
  have ok0 : canRead a.b (a.b.request) 8 :=
    ⟨by decide,by
      have := g.aligned a.b.request (by simp)
      omega,.inr (.inr (.inl (includes (by change 8 ≤ 64;decide))))⟩
  have valid0 : (a.b.request).toNat+8 ≤ 2^64 := subvalid g.args g.firstArg
  have get0 : mappedBytes (mapping a s) (a.b.request) 8 = a.b.q.offset.toBitVec :=
    (mappedWord valid0 rfl).trans (st0.offset g e.fields (fun _ ok => mappedWord ok rfl))
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 20) (dst := 5) (by decide +kernel)
    (inst334 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ src0 0 rfl (a.b.request) (BitVec.add_zero _) ok0
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [get0] at mv0 p1
  let u1 := regStep l.actualEntry 334 s 5 (a.b.q.offset.toBitVec)
  have val0 : HasWord u1 5 (a.b.q.offset.toBitVec) := word_set (validReg _ (by decide)) _
  change At (a := a) l u1 338 s at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 334,
    fetchWidth (address l.actualEntry 334) 334,[(.read,reg s .x20,8)]⟩] s u1 at r0
  have ptr0 : reg s .x20 = a.b.request := by
    change s.regs.get? .x20 = some a.b.request at src0
    simp [reg,src0]
  rw [ptr0] at r0
  have count : HasWord u1 24 (lengthValue a.b.q fit) := w.count.regKeep (by decide)
  let shifted := lengthValue a.b.q fit <<< 48
  obtain ⟨mv1,p2⟩ := one_reg e p1 (n := 6) (by decide +kernel)
    (inst338 u1 (e.controls _ p1.frame).2.2) (validReg _ (by decide)) shifted
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister])) (by
      have r1 := stage_reads l.actualEntry 338 24 _ (.inr (validReg _ (by decide))) count
      change (execute_SHIFTIOP 48 (r (BitVec.ofNat 5 24)) (r (BitVec.ofNat 5 6)) .SLLI).run (stage l.actualEntry 338 u1) = _
      simp only [execute_SHIFTIOP,run_bind,r1,run_pure]
      erw [xregWrite _ 6 (validReg _ (by decide))]
      rfl)
  let u2 := regStep l.actualEntry 338 u1 6 (shifted)
  have val1 : HasWord u2 6 (shifted) := word_set (validReg _ (by decide)) _
  change At (a := a) l u2 342 s at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 338,
    fetchWidth (address l.actualEntry 338) 338,[]⟩] u1 u2 at r1
  have lhs : HasWord u2 5 a.b.q.offset.toBitVec := val0.regKeep (by decide)
  obtain ⟨mv2,p3⟩ := one_reg e p2 (n := 5) (by decide +kernel)
    (inst342 u2 (e.controls _ p2.frame).2.2) (validReg _ (by decide)) (refValue a.b.q fit).offsetLength
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister])) (by
      have r1 := stage_reads l.actualEntry 342 5 _ (.inr (validReg _ (by decide))) lhs
      have r2 := stage_reads l.actualEntry 342 6 _ (.inr (validReg _ (by decide))) val1
      change (execute_RTYPE (r (BitVec.ofNat 5 6)) (r (BitVec.ofNat 5 5))
        (r (BitVec.ofNat 5 5)) .OR).run (stage l.actualEntry 342 u2) = _
      simp only [execute_RTYPE,run_bind,r1,r2,run_pure]
      erw [xregWrite _ 5 (validReg _ (by decide))]
      rfl)
  let u3 := regStep l.actualEntry 342 u2 5 ((refValue a.b.q fit).offsetLength)
  have val2 : HasWord u3 5 ((refValue a.b.q fit).offsetLength) := word_set (validReg _ (by decide)) _
  change At (a := a) l u3 346 s at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 342,
    fetchWidth (address l.actualEntry 342) 342,[]⟩] u2 u3 at r2
  have sp3 : HasWord u3 2 (a.b.fp .linuxRV) := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact h.sp
  have ok3 : canWrite a.b (localPtr .linuxRV a.b 72) 8 :=
    ⟨by decide,by
      rw [localNat g (n := 8) (by decide) (by decide)]
      change ((a.b.fp .linuxRV).toNat + 184) % 8 = 0
      have := g.fp_aligned
      omega,localWrite g (by decide) (by decide)⟩
  obtain ⟨mv3,p4⟩ := one_store8 e p3 (base := 2) (src := 5) (by decide +kernel)
    (inst346 u3 (e.controls _ p3.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (localPtr .linuxRV a.b 72) sp3 val2
    184 rfl rfl ok3 ok3.2.1
  have trunc3 : ((refValue a.b.q fit).offsetLength : Address).setWidth (8*8) = (refValue a.b.q fit).offsetLength := by simp
  rw [trunc3] at mv3 p4
  let u4 := storeStep l.actualEntry 346 u3 (a.physical (localPtr .linuxRV a.b 72)) 8 (refValue a.b.q fit).offsetLength
  have wr0 : Stored (bytes a s) (bytes a u4) (localPtr .linuxRV a.b 72) 8 (refValue a.b.q fit).offsetLength.toNat :=
    storedPatch e (stage l.actualEntry 346 u3) (g.localValid (by decide) (by decide)) ok3 (refValue a.b.q fit).offsetLength
  have st1 := st0.store g wr0 (by decide) (by decide)
  change At (a := a) l u4 348 s at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 346,
    fetchWidth (address l.actualEntry 346) 346,[(.write,reg u3 .x2+184,8)]⟩] u3 u4 at r3
  rw [reg2 sp3] at r3
  have packet : HasWord u4 21 a.b.packet := by
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact w.packet
  obtain ⟨mv4,p5⟩ := one_add e p4 (lhs := 0) (rhs := 21) (dst := 10) (by decide +kernel)
    (inst348 u4 (e.controls _ p4.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [duringCall,xreg,volatileReg,ScratchRegister]) 0 _ rfl packet rfl
  rw [show (0 : Address) + a.b.packet = a.b.packet by simp] at mv4 p5
  let u5 := regStep l.actualEntry 348 u4 10 (a.b.packet)
  have val4 : HasWord u5 10 (a.b.packet) := word_set (validReg _ (by decide)) _
  change At (a := a) l u5 350 s at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 348,
    fetchWidth (address l.actualEntry 348) 348,[]⟩] u4 u5 at r4
  have sp5 : HasWord u5 2 (a.b.fp .linuxRV) := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact h.sp
  obtain ⟨mv5,p6⟩ := one_addi e p5 (src := 2) (dst := 11) (by decide +kernel)
    (inst350 u5 (e.controls _ p5.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ sp5 176 rfl
  let u6 := regStep l.actualEntry 350 u5 11 (localPtr .linuxRV a.b 64)
  have val5 : HasWord u6 11 (localPtr .linuxRV a.b 64) := word_set (validReg _ (by decide)) _
  change At (a := a) l u6 352 s at p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 350,
    fetchWidth (address l.actualEntry 350) 350,[]⟩] u5 u6 at r5
  have keep {d : Nat} {y : Address} (before : HasWord s d y) (ne : xreg d ≠ xreg 5)
      (ne6 : xreg d ≠ xreg 6) (ne10 : xreg d ≠ xreg 10) (ne11 : xreg d ≠ xreg 11) :
      HasWord u6 d y := by
    apply HasWord.regKeep _ ne11
    apply HasWord.regKeep _ ne10
    apply HasWord.storeKeep
    apply HasWord.regKeep _ ne
    apply HasWord.regKeep _ ne6
    apply HasWord.regKeep _ ne
    exact before
  rw [refTailLog,e.located.entry]
  obtain ⟨_,head⟩ := w.head
  have pair := refPair g head wr0
  have preserve {d : Nat} {y : Address} (before : HasWord s d y) (ne : xreg d ≠ xreg 5 ∧ xreg d ≠ xreg 6 ∧ xreg d ≠ xreg 10 ∧ xreg d ≠ xreg 11) := keep before ne.1 ne.2.1 ne.2.2.1 ne.2.2.2
  exact ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),
    ⟨p6.reset,preserve h.sp (by decide),st1.keep.bank⟩,st1,pair,
    preserve w.packet (by decide),preserve w.report (by decide),
    preserve w.count (by decide),preserve w.total (by decide),val4.regKeep (by decide),val5⟩

end Quic.StreamFrame.RISCV64
