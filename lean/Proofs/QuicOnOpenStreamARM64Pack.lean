import Proofs.QuicOnOpenStreamARM64Launch
import Proofs.QuicOnOpenStreamBorrow

namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.StreamFree.Registered (subinside)

def createBuffers (a : Invocation os) (s : State) : StreamNew.Registered.Buffers :=
  ⟨a.calls.create.actualEntry,a.calls.nested.alloc.actualEntry,a.calls.nested.conn.actualEntry,
    a.calls.nested.index.actualEntry,reg s 0,reg s 1,s.sp,reg s 30,a.b.extent⟩

theorem realize (e : Loaded load a) (c : CreationReady a s) :
    createBuffers a s = a.b.newBuffers os.profile := by
  unfold createBuffers
  rw [← e.located.create,← e.located.alloc,← e.located.connIndex,← e.located.streamIndex]
  rw [c.state,c.request,c.held.sp,c.link]
  have sp : frameBase (buffers a) = a.b.childSP os.profile := by
    cases os <;> change frameBase a.b = frameBase a.b - 0 <;> bv_omega
  rw [sp]
  cases os <;> rfl

def child (e : Loaded load a) (k : CreationReady a s) (active : a.x.Active) :
    Quic.StreamNew.ARM64.Invocation os :=
  ⟨s,a.calls.create,a.calls.nested,a.b.extent,
    adapt (realize e k) (resources (k.held.view.transfer e.geometry e.input) active k.staged)⟩

theorem child_buffers (e : Loaded load a) (k : CreationReady a s) (active : a.x.Active) :
    Quic.StreamNew.ARM64.buffers (child e k active) = a.b.newBuffers os.profile := realize e k

theorem child_layout (e : Loaded load a) (k : CreationReady a s) (active : a.x.Active) :
    (child e k active).input.layout = a.x.layout :=
  adapt_layout (realize e k) (resources (k.held.view.transfer e.geometry e.input) active k.staged)

private theorem unlink_word (a b c d : BitVec 8) (w : BitVec 32)
    (h : d ++ c ++ b ++ a = w) :
    a = w.extractLsb' 0 8 ∧ b = w.extractLsb' 8 8 ∧
    c = w.extractLsb' 16 8 ∧ d = w.extractLsb' 24 8 := by
  subst w
  refine ⟨BitVec.extractLsb'_append_eq_right.symm, ?_, ?_, ?_⟩
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 8)]
    exact BitVec.extractLsb'_append_eq_right.symm
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 16),
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 16 - 8)]
    exact BitVec.extractLsb'_append_eq_right.symm
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 24),
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 24 - 8)]
    exact BitVec.extractLsb'_append_eq_left.symm

private theorem split_image :
    ∀ i ∈ List.range words.length, ∀ j ∈ List.range 4,
      words[i]!.extractLsb' (8*j) 8 = armImage[4*i+j]!.toBitVec := by decide +kernel

theorem wrapper_bytes (e : Loaded load a) (f : Framed a s) :
    readsImage s.mem.read8 (buffers a).entry (fetchImage os.profile) := by
  have img : fetchImage os.profile = armImage := by cases os <;> rfl
  rw [img]
  intro n hn
  change n < 196 at hn
  let i := n / 4
  have hi : i < words.length := by change n/4 < 49; omega
  let v := (buffers a).entry + BitVec.ofNat 64 (4*i)
  have w : s.mem.read32 v = words[i] := ((Framed.text e f).wrapper ⟨i,hi⟩).2.2
  have bytes := unlink_word (s.mem.read8 (v + 0#64)) (s.mem.read8 (v + 1#64))
    (s.mem.read8 (v + 2#64)) (s.mem.read8 (v + 3#64)) _ w
  let j := n%4
  have hj : j < 4 := Nat.mod_lt _ (by decide)
  have eq : 4*i+j = n := Nat.div_add_mod n 4
  have matchByte := split_image i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)
  rw [eq] at matchByte
  simp only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (show n < armImage.length from hn),Option.getD_some] at matchByte
  have addr : (buffers a).entry + BitVec.ofNat 64 n = v + BitVec.ofNat 64 j := by
    unfold v
    rw [BitVec.add_assoc,← BitVec.ofNat_add,eq]
  rw [addr]
  have piece (k : Nat) (hk : k < 4) :
      s.mem.read8 (v + BitVec.ofNat 64 k) = words[i].extractLsb' (8*k) 8 := by
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · exact bytes.1
    · exact bytes.2.1
    · exact bytes.2.2.1
    · exact bytes.2.2.2
  exact (piece j hj).trans matchByte

end Quic.OnOpenStream.ARM64
