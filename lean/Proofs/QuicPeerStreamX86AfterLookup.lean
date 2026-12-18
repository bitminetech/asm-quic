import Proofs.QuicPeerStreamX86Returned

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes}

theorem protect_lookup (e : Loaded load a) (spill : Spill (saveBase (buffers a)) (saved a) m)
    (w : Address) : Spill (saveBase (buffers a)) (saved a) (Quic.StreamFree.Registered.written m ((buffers a).lookupOut os.profile) w) := by
  apply spill.keep
  intro i hi
  apply wordPreserved
  have pos := e.geometry.locals.2.1
  change i < 6 at hi
  have eq : Registered.frame os.profile = 88 := by cases os <;> rfl
  have ofs : localAt os.profile = 0 := by cases os <;> rfl
  have addr := (e.geometry.slot (n := 8) (save_position a i) (by rw [eq]; omega)
    (by decide) (by omega)).2.1
  rw [addr,(lookupWord e.geometry).2.1,pos,ofs]
  omega
theorem Returned.ambientSaved (r : Returned a s t) :
    Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s := by
  have eq := r.ambient
  simp only [StreamFind.X86_64.ambient,Prod.mk.injEq] at eq
  simp only [Quic.HeapFree.X86_64.ambient,Prod.mk.injEq]
  exact ⟨eq.2.2.2.2.2,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2.1⟩

theorem Returned.restore (e : Loaded load a) (c : Looking a s) (r : Returned a s t) :
    Control a (original a) t ∧ t.rip = (buffers a).entry + BitVec.ofNat 64 63 ∧
    t.regs.rax = 0 ∧ t.regs.rbp = BitVec.ofNat 64 a.input.id.val ∧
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
  have sp : t.regs.rsp = frameBase (buffers a) := by
    rw [r.sp,c.sp,← child_stack a]; bv_omega
  have saved := r.saved
  simp only [StreamFind.X86_64.saved,List.cons.injEq,and_true] at saved
  obtain ⟨bx,bp,_,r13,_,r15⟩ := saved
  refine ⟨⟨frame,view,spill,r.live,r.ambientSaved.trans c.ambient,sp,r15.trans c.state,
    r13.trans c.output,bx.trans c.conn,owner⟩,r.pc.trans (lookup_offset a),r.status,bp.trans c.id,?_⟩
  rw [mem,wordWritten]

end Quic.PeerStream.X86_64
