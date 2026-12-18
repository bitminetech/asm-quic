import Proofs.QuicPeerStreamARM64Returned

namespace Quic.PeerStream.ARM64

open Arm64
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes}

theorem protect_lookup (e : Loaded load a) (spill : Spill (saveBase (buffers a)) (saved a) m)
    (w : Address) : Spill (saveBase (buffers a)) (saved a) (Quic.StreamFree.Registered.written m ((buffers a).lookupOut os.profile) w) := by
  apply spill.keep
  intro i hi
  apply wordPreserved
  have pos := e.geometry.locals.2.1
  change i < 12 at hi
  have eq : Registered.frame os.profile = 128 := by cases os <;> rfl
  have ofs : localAt os.profile = 96 := by cases os <;> rfl
  have addr := (e.geometry.slot (n := 8) (save_position a i) (by rw [eq]; omega)
    (by decide) (by omega)).2.1
  rw [addr,(lookupWord e.geometry).2.1,pos,ofs]
  omega
theorem Returned.restore (e : Loaded load a) (c : Looking a s) (r : Returned a s t) :
    Control a (original a) t ∧ t.pc = (buffers a).entry + BitVec.ofNat 64 72 ∧
    reg t 0 = 0 ∧ reg t 20 = BitVec.ofNat 64 a.input.id.val ∧
    wordAt (bytes t.mem) (a.b.lookupOut os.profile) = (searchKey a).word := by
  have out := outputCell e
  obtain ⟨frame,mem⟩ := store_at e c.frame (.inr out.write) r.mem
  have view := c.view.stack e.geometry out.read (searchKey a).word
  have spill := protect_lookup e c.spill (searchKey a).word
  have owner : wordAt (bytes t.mem) (a.b.localBase os.profile) = BitVec.ofNat 64 a.input.layout.base.conn := by
    rw [mem,wordPreserved]
    · exact c.owner
    · exact .inr (Nat.le_of_eq (lookupWord e.geometry).2.1.symm)
  rw [← mem] at view spill
  have sp : t.sp = frameBase (buffers a) := by
    rw [r.sp,c.sp,← child_stack a]
  have saved := r.saved
  simp only [StreamFind.ARM64.saved,List.cons.injEq,and_true] at saved
  obtain ⟨r18,r19,r20,_,_,r23,r24,_⟩ := saved
  refine ⟨⟨frame,view,spill,r.live,(congrArg State.vregs r.ambient).trans c.vector,
    (congrArg State.tpidrEl0 r.ambient).trans c.thread,(congrArg State.fpsr r.ambient).trans c.fpsr,
    ⟨r18.trans c.reserved.1,rfl⟩,sp,r24.trans c.state,r23.trans c.output,r19.trans c.conn,owner⟩,
    r.pc.trans (lookup_offset a),r.status,r20.trans c.id,?_⟩
  rw [mem,wordWritten]

end Quic.PeerStream.ARM64
