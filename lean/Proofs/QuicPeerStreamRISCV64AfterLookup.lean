import Proofs.QuicPeerStreamRISCV64Returned

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {m : Bytes}

theorem protect_lookup (e : Loaded load a) (spill : Spill (saveBase (buffers a)) (saved a) m)
    (w : Address) : Spill (saveBase (buffers a)) (saved a) (Quic.StreamFree.Registered.written m ((buffers a).lookupOut .linuxRV) w) := by
  apply spill.keep
  intro i hi
  apply wordPreserved
  have pos := e.geometry.locals.2.1
  change i < 13 at hi
  have eq : Registered.frame .linuxRV = 144 := by rfl
  have ofs : localAt .linuxRV = 112 := by rfl
  have addr := (e.geometry.slot (n := 8) (save_position a i) (by rw [eq]; omega)
    (by decide) (by omega)).2.1
  rw [addr,(lookupWord e.geometry).2.1,pos,ofs]
  omega
theorem Returned.keep (r : Returned a s t) {k : Nat} {v : Address}
    (h : HasWord s k v) (nz : k ≠ 0) (free : ¬ StreamFind.RISCV64.Scratch (xreg k)) :
    HasWord t k v := by
  simp only [HasWord,if_neg nz] at h ⊢
  rw [← r.saved _ free]; exact h

theorem Returned.store (e : Loaded load a) (c : Looking a s) (r : Returned a s t) :
    Framed a t ∧ bytes a t = Quic.StreamFree.Registered.written (bytes a s)
      (a.b.lookupOut .linuxRV) (searchKey a).word := by
  have cell := outputCell e
  have allow : canWrite a.b (a.b.lookupOut .linuxRV) 8 :=
    ⟨.inr (.inr rfl),cell.aligned,.inr (.inr cell.write)⟩
  have post := c.frame.1.trans (patch_frame e s _ _ (searchKey a).word allow)
  have frame : CallFrame a t := by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      refine (c.frame.1.regs i hi).trans (r.saved _ ?_)
      intro bad
      apply hi
      unfold StreamFind.RISCV64.Scratch at bad
      rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [duringCall,volatileReg,ScratchRegister]
    · intro i hi; rw [r.mem]; exact post.ram i hi
    · intro i hi; rw [r.mem]; exact post.retains i hi
  have mem := (bytes_mem_congr (a := a) r.mem).trans
    (store_bytes (s := s) e cell.fit allow (searchKey a).word)
  exact ⟨c.frame.word frame allow mem,mem⟩

theorem Returned.restore (e : Loaded load a) (c : Looking a s) (r : Returned a s t) :
    Control a (original a) t ∧ t.regs.get? .PC = some (address (buffers a).entry 72) ∧
    HasWord t 10 (0) ∧ HasWord t 18 (BitVec.ofNat 64 a.input.id.val) ∧
    wordAt (bytes a t) (a.b.lookupOut .linuxRV) = (searchKey a).word := by
  have out := outputCell e
  obtain ⟨frame,mem⟩ := r.store e c
  have view := c.view.stack e.geometry out.read (searchKey a).word
  have spill := protect_lookup e c.spill (searchKey a).word
  have owner : wordAt (bytes a t) (a.b.localBase .linuxRV) = BitVec.ofNat 64 a.input.layout.base.conn := by
    rw [mem,wordPreserved]
    · exact c.owner
    · exact .inr (Nat.le_of_eq (lookupWord e.geometry).2.1.symm)
  rw [← mem] at view spill
  have sp := r.keep c.sp (by decide) (by simp [xreg,StreamFind.RISCV64.Scratch])
  rw [← child_stack a] at sp
  refine ⟨⟨frame,view,spill,sp,r.keep c.state (by decide) (by simp [xreg,StreamFind.RISCV64.Scratch]),
    r.keep c.output (by decide) (by simp [xreg,StreamFind.RISCV64.Scratch]),
    r.keep c.conn (by decide) (by simp [xreg,StreamFind.RISCV64.Scratch]),owner⟩,
    r.pc,r.status,r.keep c.id (by decide) (by simp [xreg,StreamFind.RISCV64.Scratch]),?_⟩
  rw [mem,wordWritten]

end Quic.PeerStream.RISCV64
