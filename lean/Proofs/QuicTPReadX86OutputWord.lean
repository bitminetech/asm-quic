import Proofs.QuicTPReadX86Output

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}



open Quic.TPWrite.X86_64 (repeatStep emptyStep moveByte byteWrite)
variable {off src dst count : Nat}

theorem byteEq (u : Mem) (ptr : Address) (val : BitVec 8) (x : Address) :
    bytes (u.write ptr val) x.toNat = if x = ptr then UInt8.ofBitVec val else bytes u x.toNat :=
  byteWrite _ _ _ _

theorem byteAway (u : Mem) (ptr : Address) (val : BitVec 8) (k : Nat) (ne : k ≠ ptr.toNat) :
    bytes (u.write ptr val) k = bytes u k := by
  by_cases h : k < 2^64
  · have pos : (BitVec.ofNat 64 k).toNat = k := Nat.mod_eq_of_lt h
    have miss : BitVec.ofNat 64 k ≠ ptr := fun eq => ne (pos.symm.trans (congrArg BitVec.toNat eq))
    rw [← pos,byteEq,if_neg miss]
  · simp [bytes,Quic.HeapFree.X86_64.bytes,h]

theorem Moving.round (e : Loaded l a) (c : Children Cpu)
    (plan : Transfer os.profile a.b off src dst count) (hi : i < count)
    (h : Moving a s m off src dst count i) :
    ∃ t, Route engine os.profile a.b c
      ((outputByteLog os.profile a.b off src dst i).map Observation.step) s t ∧
      Moving a t m off src dst count (i+1) := by
  have g := e.geometry
  have mark := h.entry
  let x := relativeAddress (cell os.profile a.b src) i
  let y := relativeAddress (fieldAddr a.b dst) i
  obtain ⟨xs,xp,yd,yp,scope⟩ := plan.access e hi
  have nonzero : s.regs.rcx ≠ 0 := by
    have := plan.dest
    unfold extent at this
    rw [h.remaining,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    simp;omega
  let t := step moveByte s
  have eq := repeatStep s mark.live mark.df nonzero
  have store : t.mem = s.mem.write y (s.mem.read x) := by
    unfold x y;rw [← h.toPtr,← h.fromPtr];exact congrArg Cpu.mem eq
  have f : Framed a t := by
    apply mark.frame.extend
    rw [store]
    intro v miss
    rw [byteRead,if_neg (show v ≠ y from fun same => miss (.inl (same.symm ▸ yd)))]
  have kept : ∀ v : Address, (a.b.scratch os.profile).Contains v → bytes t.mem v.toNat = bytes s.mem v.toNat := by
    intro v hit
    have ne : v ≠ y := by
      rintro rfl
      exact g.recordApart (r := a.b.stack os.profile) (by simp) _ yd
        (Quic.StreamFree.Registered.submem (Geometry.scratchStack _ _) hit)
    rw [store,byteEq,if_neg ne]
  have pre : CopiedPrefix os.profile a.b m (bytes t.mem) src dst (i+1) := by
    refine ⟨fun v hv => (kept v hv).trans (h.buffer.kept v hv),?_,?_⟩
    · intro j miss
      refine Eq.trans ?_ (h.buffer.same j (by omega))
      unfold view
      rw [store];exact byteAway _ _ _ _ (by unfold y;omega)
    intro j hj
    by_cases ji : j = i
    · subst j
      unfold view
      rw [store,← yp,byteEq,if_pos rfl,← xp,← h.buffer.kept _ xs]
      exact (Quic.StreamAdvance.X86_64.bytes_address _ _).symm
    refine Eq.trans ?_ (h.buffer.copied j (by omega))
    unfold view
    rw [store];exact byteAway _ _ _ _ (by unfold y;omega)
  have path : Path engine os.profile a.b (outputByteLog os.profile a.b off src dst i) s t := by
    have r := wrapperAt e.geometry (size os _) off moveByte
      (by rcases plan.site with rfl|rfl <;> decide +kernel)
      (Framed.text e mark.frame).wrapper mark.pc mark.live
      (by rcases plan.site with rfl|rfl <;> decide +kernel)
      (show step moveByte s = t from rfl) (.nil _)
    have nz : s.regs.rcx ≠ 0#64 := nonzero
    simpa [outputByteLog,observe,moveByte,nz,h.fromPtr,h.toPtr,mark.pc] using r
  have next : CommitAt a t off := by
    refine ⟨f,?_,?_,?_,?_,?_,?_,mark.bankKeep e kept⟩ <;> unfold t <;> rw [eq]
    all_goals first | exact mark.live | exact mark.pc | exact mark.sp | exact mark.conn |
      exact mark.df | exact mark.ambient
  refine ⟨t,.block path scope,next,?_,?_,?_,pre⟩
  · unfold t;rw [eq];change s.regs.rsi+1 = _
    rw [h.fromPtr,relativeAddress,relativeAddress,BitVec.add_assoc,BitVec.ofNat_add];rfl
  · unfold t;rw [eq];change s.regs.rdi+1 = _
    rw [h.toPtr,relativeAddress,relativeAddress,BitVec.add_assoc,BitVec.ofNat_add];rfl
  · unfold t;rw [eq];change s.regs.rcx-1 = _
    rw [h.remaining,show count-i = count-(i+1)+1 by omega,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _

end Quic.TPRead.X86_64
