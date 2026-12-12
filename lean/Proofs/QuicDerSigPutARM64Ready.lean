import Proofs.QuicDerSigPutARM64Trace
import Proofs.QuicDerSigPutARM64Finish

namespace Quic.DerSigPut.ARM64
open Arm64
open Quic.Baseline (Address)
open Quic.DerIntPut (address contains_address contains_subregion region callReturn)
open Quic.Put24.Contract (Load)

theorem finishReady {os : OS} {l a b : Load os.profile} {s u t v z : State}
    (entry : Loaded os l s) (linked : Linked l a b)
    (first : FirstCall os l a s u t) (second : SecondCall os l b s t v z) :
    FinishInput l.actualEntry (nestedEntry l) z ∧ z.sp = (key (os := os) l s).stackBase os.profile := by
  let p := key (os := os) l s
  let frame := p.stackBase os.profile
  have mem := twoCallMemory entry first second
  have saved := secondSaved entry first second
  have stack : z.sp = frame := by
    have keep := congrArg State.sp second.calleeFrame.2
    change z.sp = v.sp at keep
    have init : v.sp = (Quic.DerIntPut.ARM64.key (os := os) b v).stack := rfl
    rw [second.sameKey] at init
    exact keep.trans (init.trans (by cases os <;> rfl))
  have dst : z.mem.read64 (z.sp + 24) = p.dst := by rw [stack]; exact saved.destination
  have cnt : z.mem.read64 (z.sp + 32) = p.written := by rw [stack]; exact saved.count
  have pc : z.pc = address l.actualEntry 60 := by
    have ret : callReturn b = address l.actualEntry 60 := by
      rw [callReturn, linked.secondCall]
      change address (address l.actualEntry (nestedSite os.profile true)) os.profile.callLength = _
      rw [Quic.DerIntPut.address_add, callOffset]
      rfl
    exact second.calleeRun.2.1.trans ret
  have align : z.spAligned = true := by
    have keep := congrArg State.sp second.calleeFrame.2
    change z.sp = v.sp at keep
    have mask : z.sp &&& 15#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      change z.sp.toNat &&& (2 ^ 4 - 1) = 0
      rw [Nat.and_two_pow_sub_one_eq_mod, keep]
      exact second.loaded.stackAligned
    simp [State.spAligned, mask]
  have code (a : Address) (h : (region p.entry imageARM64.length).Contains a) :
      ¬ p.destination.Contains a ∧ ¬ p.writtenWord.Contains a ∧ ¬ (p.stack os.profile).Contains a := by
    have separate := entry.geometry.privateWritable
    exact ⟨fun hd => separate p.destination List.mem_cons_self _
        (List.mem_cons_of_mem _ List.mem_cons_self) _ hd h,
      fun hw => separate p.writtenWord (List.mem_cons_of_mem _ List.mem_cons_self) _
        (List.mem_cons_of_mem _ List.mem_cons_self) _ hw h,
      fun hs => separate (p.stack os.profile) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) _
        (List.mem_cons_of_mem _ List.mem_cons_self) _ hs h⟩
  have img := mem.image entry.image (fun i hi h => by
    have ⟨hd, _, hs⟩ := code _ (contains_address entry.geometry.codeValid.1 hi)
    exact h.elim hd (fun h => hs (stackWritableInside h)))
  refine ⟨⟨pc, second.live, img, align, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, stack⟩
  · intro i hi
    rw [stack]
    exact mem.readable _ _ (entry.stackWordRead i hi)
  · rw [dst]
    have h := entry.destinationWritable 0 (by decide)
    rw [Quic.DerIntPut.address_zero] at h
    simpa only [Memory.canWrite, Memory.allPerm, mem.perm] using h
  · rw [dst]
    simpa only [Memory.canWrite, Memory.allPerm, mem.perm] using entry.destinationWritable 1 (by decide)
  · rw [cnt]
    simpa only [Memory.canWrite, Memory.allPerm, mem.perm] using entry.writtenWritable
  · intro i hi
    rw [dst, cnt, stack]
    have valid : (region frame 64).Valid := by cases os <;> exact entry.geometry.stackValid
    have spot : (p.stack os.profile).Contains (address frame i) := by cases os <;> exact contains_address valid hi
    exact ⟨fun hh => entry.geometry.outputDisjoint.2.1 _
        (Quic.DerIntPut.contains_mono (show 2 ≤ 72 by decide) hh) spot,
      fun hc => entry.geometry.outputDisjoint.2.2 _ hc spot⟩
  · intro i hi
    rw [dst, cnt]
    have ⟨hd, hw, _⟩ := code _ (contains_address entry.geometry.codeValid.1 hi)
    exact ⟨fun hh => hd (Quic.DerIntPut.contains_mono (show 2 ≤ 72 by decide) hh), hw⟩
  · rw [dst]
    have valid := entry.geometry.valuesValid.2.1
    exact Nat.le_trans (Nat.add_le_add_left (show 2 ≤ 72 by decide) _) valid
  · rw [cnt]
    exact entry.geometry.valuesValid.2.2

end Quic.DerSigPut.ARM64
