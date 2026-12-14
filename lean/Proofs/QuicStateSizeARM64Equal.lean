import Proofs.QuicStateSizeARM64Finish

namespace Quic.StateSize.ARM64

open Arm64 hiding TraceEvent
open Quic.Baseline (Address Region Equal)
open Quic.Put24.Contract (Load Profile Event)
open Quic.Layout.ARM64 (OS configPtr extentPtr outputPtr byteAt)
open Quic.Layout.Registered (Observation)
open Quic.StateSize.Registered
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.CloseTimer.ARM64 (word_roundtrip write64_readOutside write64_canRead)
open Quic.ShellInit.ARM64 (saveBase saved slot saveWords savePre save readPair readLast alignedMask saveAligned atSite)
open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)

variable {os : OS} {l : Load os.profile} {a : Invocation os}
open Quic.Layout.ARM64 (readWord_at)

open Quic.Layout (Result Outcome status)
private theorem readWordByte (m : Memory) (p w : Address) (i : Nat) (hi : i < 8) :
    (m.write64 p w).read8 (p + BitVec.ofNat 64 i) = w.extractLsb' (8 * i) 8 := by
  have small : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases small with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Memory.write64, Memory.write8, Memory.read8, BitVec.extractLsb'] <;> rfl

private theorem toLE_extract (v : Address) (j : Nat) (h : j < 8) :
    (EthLib.Base.ByteOrder.toLE 8 v.toNat).getD j 0 =
      UInt8.ofBitVec (v.extractLsb' (8*j) 8) := by
  apply UInt8.toNat_inj.mp
  simp [EthLib.Base.ByteOrder.toLE, Vector.getD, h, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]


theorem value (e : Entry os l a) {t : State} (mem : t.mem = finalMem a.cpu) :
    (registered os).value l a t := by
  intro n hn
  change output (cfg a.cpu) = some n at hn
  have bound : n < 2^64 := by
    rcases outcomes (cfg a.cpu) with bad|⟨r,good,h⟩
    · simp [output,bad] at hn
    · simp [output,good] at hn
      exact hn ▸ h
  refine ⟨bound,?_⟩
  intro i hi
  change some (UInt8.ofBitVec (t.mem.read8 (extentPtr a.cpu + BitVec.ofNat 64 i))) = _
  rw [mem,finalMem,hn]
  dsimp only
  rw [readWordByte _ _ _ _ hi,← toLE_extract _ _ hi,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  rfl

theorem frame (e : Entry os l a) {t : State} (mem : t.mem = finalMem a.cpu) :
    (registered os).frame l a t := by
  intro v outside no
  change ¬ ((buffers l a).scratch os.profile).Contains v at outside
  rw [(scratchEq l a).2] at outside
  change success (cfg a.cpu) = true → ¬ (resultRegion a.cpu).Contains v at no
  have f := (preserved e.start (reference (cfg a.cpu))).safe
  change some (UInt8.ofBitVec (t.mem.read8 v)) = some (UInt8.ofBitVec (a.cpu.mem.read8 v))
  rw [mem,finalMem]
  cases h : output (cfg a.cpu) with
  | none => exact congrArg (fun w => some (UInt8.ofBitVec w)) (f.outside v outside)
  | some n =>
    have store : MemoryFrame (resultRegion a.cpu).Contains (laidOut a.cpu (reference (cfg a.cpu)))
        ((laidOut a.cpu (reference (cfg a.cpu))).write64 (extentPtr a.cpu) (BitVec.ofNat 64 n)) :=
      .word _ _ _ (fun _ hi => inside e.geometry.outputValid hi)
    exact congrArg (fun w => some (UInt8.ofBitVec w))
      ((store.outside v (no (by rw [success,h]; rfl))).trans (f.outside v outside))

theorem past (e : Entry os l a) {u t : State} {ok : Bool}
    (run : Fetched (program os l.actualEntry) u (exitTrace l.actualEntry a.cpu ok) t)
    (abi : savedFrame a.cpu t) :
    (registered os).leave l a u ((postPlan ok).map (Site.event os.profile (buffers l a))) t := by
  refine ⟨_,run,abi.1.trans e.ret,?_,?_⟩
  · intro ev hit eq
    have diff (i : Nat) (h : i < 27) : atSite l.actualEntry i ≠ resume l := by
      intro same
      have yes : (buffers l a).code os.profile |>.Contains (atSite l.actualEntry i) :=
        inside e.geometry.codeValid (by cases os <;> change 4*i < 108 <;> omega)
      apply e.geometry.outside _ (by exact List.mem_cons_self)
      rw [same,← e.ret] at yes
      exact yes
    cases ok <;> simp only [exitTrace,endTrace,Bool.false_eq_true,if_false,if_true,List.append_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hit
    · rcases hit with h|h|h|h|h|h|h|h|h <;> subst ev
      · exact diff 16 (by decide) eq
      · exact diff 19 (by decide) eq
      · exact diff 20 (by decide) eq
      · exact diff 21 (by decide) eq
      · exact diff 22 (by decide) eq
      · exact diff 23 (by decide) eq
      · exact diff 24 (by decide) eq
      · exact diff 25 (by decide) eq
      · exact diff 26 (by decide) eq
    · rcases hit with h|h|h|h|h|h|h|h|h|h|h <;> subst ev
      · exact diff 16 (by decide) eq
      · exact diff 17 (by decide) eq
      · exact diff 18 (by decide) eq
      · exact diff 19 (by decide) eq
      · exact diff 20 (by decide) eq
      · exact diff 21 (by decide) eq
      · exact diff 22 (by decide) eq
      · exact diff 23 (by decide) eq
      · exact diff 24 (by decide) eq
      · exact diff 25 (by decide) eq
      · exact diff 26 (by decide) eq

  · have ss : stackSize os.profile = 144 := by cases os <;> rfl
    cases ok <;> simp [postPlan,Site.event,buffers,exitTrace,endTrace,atSite,toObs,stackBase,ss,
      save_eq,work,BitVec.add_assoc]

def bridge (os : OS) : Bridge (registered os) where
  checked := Quic.Layout.ARM64.equal os
  invariant := fun l a s => s = child l.actualEntry a.cpu
  geometry := fun _ _ e => e.geometry
  safe := by intro ok; cases os <;> cases ok <;> decide +kernel
  bound := by intro ok; cases os <;> cases ok <;> decide +kernel
  start := fun _ _ e => ⟨_,_,prepared e⟩
  setup := by
    intro l a tr s e run
    obtain ⟨trace,same⟩ := Segment.unique run (prepared e)
    subst s
    exact ⟨trace,ready e,rfl⟩
  finish := by
    intro l a s t e same _ out
    subst s
    obtain ⟨u,run,mem,ret,abi⟩ := finish e out
    have done := past e run abi
    refine ⟨⟨_,_,done⟩,?_⟩
    intro tr r leave
    obtain ⟨trace,eq⟩ := Segment.unique leave done
    subst r
    exact ⟨trace,abi,(congrArg some ret).trans out.status,value e mem,frame e mem⟩

theorem linux_equal : LinuxExpected := (bridge .linux).equal
theorem windows_equal : WindowsExpected := (bridge .windows).equal
theorem macos_equal : MacosExpected := (bridge .macos).equal

end Quic.StateSize.ARM64
