import Proofs.QuicStateSizeARM64Geometry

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

def layoutRegion (s : State) : Region := ⟨work s+16,32⟩

theorem layoutNat (e : Entry os l a) :
    (work a.cpu+16).toNat = (work a.cpu).toNat+16 :=
  offset_nat e.start.valid (d := 16) (w := 32) (by change 16+32 ≤ 144; decide) (by decide)

theorem layoutInside (e : Entry os l a) (v : Address) (h : (layoutRegion a.cpu).Contains v) :
    (scratch a.cpu).Contains v := by
  change (work a.cpu+16).toNat ≤ v.toNat ∧ v.toNat < (work a.cpu+16).toNat+32 at h
  change (work a.cpu).toNat ≤ v.toNat ∧ v.toNat < (work a.cpu).toNat+144
  rw [layoutNat e] at h
  omega

theorem layoutCode (e : Entry os l a) :
    (buffers l a).child os.profile = ⟨a.child.actualEntry,Quic.Layout.Registered.armImage.length⟩ := by
  cases os <;> rfl

theorem ready (e : Entry os l a) : Ready (registered os) l a (child l.actualEntry a.cpu) := by
  let s := a.cpu
  let u := child l.actualEntry s
  have key := childKeyCorrect e
  have cfg : (Quic.Layout.ARM64.key os a.child u).configExtent = 192 := by rw [key]; rfl
  have len : (Quic.Layout.ARM64.key os a.child u).outputExtent = 32 := by rw [key]; rfl
  refine ⟨?_,key,?_⟩
  · have valid : (work s).toNat + 144 ≤ 2^64 := e.start.valid
    have align : (work s).toNat % 16 = 0 := workAligned e
    have out : (work s + 16).toNat = (work s).toNat + 16 := layoutNat e
    have f := frame15 e.start
    have codeFit := e.geometry.layoutValid
    rw [layoutCode e] at codeFit
    change Quic.Layout.ARM64.Entry os a.child u
    refine ⟨e.running,layoutImage e,(locations e).1.symm,?_,e.geometry.align.1,?_,?_,align,?_,?_,?_,
      codeFit,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [(locations e).2,BitVec.add_assoc]; rfl
    · change (work s).toNat % 8 = 0; omega
    · change (work s + 16).toNat % 8 = 0; omega
    · rw [cfg]; exact e.geometry.inputValid
    · change (work s).toNat+16 ≤ 2^64; omega
    · rw [len]; change (work s+16).toNat+32 ≤ 2^64; omega
    · intro i hi
      rw [cfg] at hi
      exact f.readable _ _ (e.configRead i hi)
    · intro i hi
      exact f.readable _ _ (e.readStack i 8 (by omega))
    · intro i hi
      rw [len] at hi
      change (extents s).canWrite (work s + 16 + BitVec.ofNat 64 i) 8 = true
      rw [f.writeable,BitVec.add_assoc,show (16 : Address) = BitVec.ofNat 64 16 from rfl,
        ← BitVec.ofNat_add]
      exact e.writeStack _ _ (by omega)
    · rw [cfg,len]
      exact fun v hv => frameApart e (r := (buffers l a).input) (by simp) _ (layoutInside e v hv)
    · rw [len]
      intro v hv he
      change (work s + 16).toNat ≤ v.toNat ∧ _ at hv
      change _ ∧ v.toNat < (work s).toNat + 16 at he
      omega
    · rw [len,← layoutCode e]
      exact fun v hv => frameApart e (r := (buffers l a).child os.profile)
        (by simp) v (layoutInside e v hv)
    · rw [len]; exact layoutLink e
  · change Quic.Layout.evaluate (Quic.Layout.ARM64.key os a.child u).configExtent
      (Quic.Layout.ARM64.key os a.child u).outputExtent (byteAt u (configPtr u)) = _
    rw [cfg,len]
    exact publicReference _ _ (configuration e)

theorem prepared (e : Entry os l a) :
    (registered os).enter l a (prePlan.map (Site.event os.profile (buffers l a))) (child l.actualEntry a.cpu) := by
  let b := l.actualEntry
  let s := a.cpu
  refine ⟨_,setup e.start,(locations e).1.symm,?_,?_⟩
  · intro ev hit same
    have diff (i : Nat) (h : i < 27) : atSite b i ≠ a.child.actualEntry := by
      intro eq
      have yes : (buffers l a).code os.profile |>.Contains (atSite b i) := by
        exact inside e.geometry.codeValid (by cases os <;> change 4*i < 108 <;> omega)
      apply e.geometry.distinct _ yes
      rw [eq,layoutCode e]
      exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by change 0 < 392; decide)⟩
    simp only [preTrace,setupTrace,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with (h|h|h|h|h|h|h)|(h|h|h|h|h|h|h|h|h) <;> subst ev
    · exact diff 0 (by decide) same
    · exact diff 1 (by decide) same
    · exact diff 2 (by decide) same
    · exact diff 3 (by decide) same
    · exact diff 4 (by decide) same
    · exact diff 5 (by decide) same
    · exact diff 6 (by decide) same
    · exact diff 7 (by decide) same
    · exact diff 8 (by decide) same
    · exact diff 9 (by decide) same
    · exact diff 10 (by decide) same
    · exact diff 11 (by decide) same
    · exact diff 12 (by decide) same
    · exact diff 13 (by decide) same
    · exact diff 14 (by decide) same
    · exact diff 15 (by decide) same

  · have ss : stackSize os.profile = 144 := by cases os <;> rfl
    simp [prePlan,Site.event,buffers,preTrace,setupTrace,atSite,toObs,stackBase,ss,
      save_eq,work,BitVec.add_assoc]

end Quic.StateSize.ARM64
