import Proofs.QuicOnClientHelloRISCV64OctetStage

noncomputable section
namespace Quic.OnClientHello.RISCV64.Octet
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)

theorem prepareByte (k : ByteField) (e : Loaded l a) (c : Children RAMMachine)
    {cur : Address} {hi : UInt8} {xs : Wire}
    (p0 : At (a := a) l s (wordOffset k)) (sp : HasWord s 2 (a.b.fp .linuxRV))
    (start : HasWord s 10 cur)
    (input : Span a.b (bytes a s) cur (hi::xs)) :
    ∃ t, Route engine .linuxRV a.b c ((prepareLog k a.b cur).map Observation.step) s t ∧
      At (a := a) l t (wordOffset k + 20) ∧
      BytePrep .linuxRV a.b (bytes a s) (bytes a t) cur hi ∧
      HasWord t 2 (a.b.fp .linuxRV) ∧ HasWord t 10 (slot .linuxRV a.b 0) ∧
      HasWord t 11 (slot .linuxRV a.b 8) ∧ HasWord t 12 (slot .linuxRV a.b 16) ∧
      ∀ {j v}, xreg j ≠ xreg 10 → xreg j ≠ xreg 11 → xreg j ≠ xreg 12 →
        xreg j ≠ xreg 5 → HasWord s j v → HasWord t j v := by
  obtain ⟨u0,run,pos0,done,kept⟩ := stageByte k e c p0 sp start input
  have sp0 : HasWord u0 2 (a.b.fp .linuxRV) := kept (by decide) sp
  obtain ⟨r0,pos1⟩ := one_addi e pos0 (src := 2) (dst := 10)
    (by cases k <;> decide +kernel) (prep14 k u0 (e.controls _ pos0.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp0 112 rfl
  let u1 := regStep l.actualEntry (wordOffset k+14) u0 10 (slot .linuxRV a.b 0)
  have wd0 : instructionWidth (wordOffset k+14) = 2 := by cases k <;> rfl
  rw [wd0] at pos1
  change At (a := a) l u1 (wordOffset k+16) at pos1
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := sp0.regKeep (by decide)
  have arg0 : HasWord u1 10 (slot .linuxRV a.b 0) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,pos2⟩ := one_addi e pos1 (src := 2) (dst := 11)
    (by cases k <;> decide +kernel) (prep16 k u1 (e.controls _ pos1.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp1 120 rfl
  let u2 := regStep l.actualEntry (wordOffset k+16) u1 11 (slot .linuxRV a.b 8)
  have wd1 : instructionWidth (wordOffset k+16) = 2 := by cases k <;> rfl
  rw [wd1] at pos2
  change At (a := a) l u2 (wordOffset k+18) at pos2
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.regKeep (by decide)
  have arg1 : HasWord u2 11 (slot .linuxRV a.b 8) := word_set (validReg _ (by decide)) _
  obtain ⟨r2,pos3⟩ := one_addi e pos2 (src := 2) (dst := 12)
    (by cases k <;> decide +kernel) (prep18 k u2 (e.controls _ pos2.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp2 128 rfl
  let u3 := regStep l.actualEntry (wordOffset k+18) u2 12 (slot .linuxRV a.b 16)
  have wd2 : instructionWidth (wordOffset k+18) = 2 := by cases k <;> rfl
  rw [wd2] at pos3
  change At (a := a) l u3 (wordOffset k+20) at pos3
  have sp3 : HasWord u3 2 (a.b.fp .linuxRV) := sp2.regKeep (by decide)
  have arg2 : HasWord u3 12 (slot .linuxRV a.b 16) := word_set (validReg _ (by decide)) _
  have path := r0.path.append (r1.path.append r2.path)
  have log :
      [observe (address l.actualEntry (wordOffset k+14)) (wordOffset k+14) u0,
       observe (address l.actualEntry (wordOffset k+16)) (wordOffset k+16) u1,
       observe (address l.actualEntry (wordOffset k+18)) (wordOffset k+18) u2] =
      (prepareLog k a.b cur).drop 5 := by
    rw [← e.located.entry]
    cases k <;> rfl
  change Path engine .linuxRV a.b [_,_,_] u0 u3 at path
  rw [log] at path
  have scope : Scoped .linuxRV a.b ((prepareLog k a.b cur).drop 5) :=
    fun ev he => prepareScope k e (by simpa using (input.location (i := 0) (by simp)).2.1) ev (List.mem_of_mem_drop he)
  have all := run.append (.block path scope)
  rw [← List.map_append,List.take_append_drop] at all
  refine ⟨_,all,pos3,done,sp3,?_,arg1.regKeep (by decide),arg2,?_⟩
  · apply HasWord.regKeep _ (by decide)
    exact arg0.regKeep (by decide)
  · intro j v ne0 ne1 ne2 ne4 before
    apply HasWord.regKeep _ ne2
    apply HasWord.regKeep _ ne1
    exact (kept ne4 before).regKeep ne0

end Quic.OnClientHello.RISCV64.Octet
