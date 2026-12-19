import Proofs.QuicTPReadRISCV64AcceptedTag

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {q : Pending} {next id : Address}

set_option linter.unusedSimpArgs false
private abbrev rr : BitVec 5 → regidx := .Regidx
private abbrev cr : BitVec 3 → cregidx := .Cregidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

theorem sizeMoveDecode0 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 154).run s = .ok (.C_MV (rr 22,rr 11)) s := by
  change (encdec_compressed_backwards 0x8b2e).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem sizeMoveDecode1 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 156).run s = .ok (.C_MV (rr 11,rr 20)) s := by
  change (encdec_compressed_backwards 0x85d2).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

def sizeMoves (b : Buffers) : List Event :=
  [⟨b.entry+150,fetchWidth (address b.entry 150) 150,[]⟩,
   ⟨b.entry+154,fetchWidth (address b.entry 154) 154,[]⟩,
   ⟨b.entry+156,fetchWidth (address b.entry 156) 156,[]⟩]

theorem sizeStart (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 150 cur wire q) (src : HasWord s 10 next) (tag : HasWord s 11 id)
    (nz : next ≠ 0) :
    ∃ t, Route engine .linuxRV a.b c ((sizeMoves a.b).map Observation.step) s t ∧
      LoopAt l a t 158 cur wire q ∧ HasWord t 10 next ∧ HasWord t 11 a.b.stop ∧
      HasWord t 22 id ∧ bytes a t = bytes a s := by
  have branch := one_branch e h.pc (lhs := 10) (rhs := 0) (target := 1054)
    (by decide +kernel) (rejectDecode3 s (e.controls _ h.pc.frame).2.2) .eq 904 next 0
    (.inr (validReg _ (by decide))) (.inl rfl) src rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,nz,decide_false,Bool.false_eq_true,if_false] at branch
  let y := skipStep l.actualEntry 150 s
  have skipPC : At (a := a) l y 154 := branch.2
  obtain ⟨r0,p1⟩ := one_add e skipPC (lhs := 0) (rhs := 11) (dst := 22) (by decide +kernel)
    (sizeMoveDecode0 y (e.controls _ skipPC.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl tag.skip rfl
  rw [show (0 : Address) + id = id by simp] at r0 p1
  let u := regStep l.actualEntry 154 y 22 id
  change At (a := a) l u 156 at p1
  have savedID : HasWord u 22 id := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 20) (dst := 11) (by decide +kernel)
    (sizeMoveDecode1 u (e.controls _ p1.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl (h.stop.skip.regKeep (by decide)) rfl
  rw [show (0 : Address) + a.b.stop = a.b.stop by simp] at r1 p2
  let v := regStep l.actualEntry 156 u 11 a.b.stop
  change At (a := a) l v 158 at p2
  have path : Path engine .linuxRV a.b (sizeMoves a.b) s v := by
    have log : [observe (address l.actualEntry 150) 150 s,
        observe (address l.actualEntry 154) 154 y,observe (address l.actualEntry 156) 156 u] = sizeMoves a.b := by
      rw [← e.located.entry];rfl
    rw [← log]
    exact branch.1.path.append (r0.path.append r1.path)
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  have scope : Scoped .linuxRV a.b (sizeMoves a.b) :=
    .cons (e.geometry.observed (d := 150) (by change 150 + _ ≤ 1088;have := (fw 150).2;omega) (fw 150).1 noAccess)
      (.cons (e.geometry.observed (d := 154) (by change 154 + _ ≤ 1088;have := (fw 154).2;omega) (fw 154).1 noAccess)
      (.cons (e.geometry.observed (d := 156) (by change 156 + _ ≤ 1088;have := (fw 156).2;omega) (fw 156).1 noAccess) .empty))
  exact ⟨v,.block path scope,⟨p2,
    (h.sp.skip.regKeep (by decide)).regKeep (by decide),(h.conn.skip.regKeep (by decide)).regKeep (by decide),
    (h.cursor.skip.regKeep (by decide)).regKeep (by decide),(h.stop.skip.regKeep (by decide)).regKeep (by decide),
    (h.seen.skip.regKeep (by decide)).regKeep (by decide),h.mem⟩,
    (src.skip.regKeep (by decide)).regKeep (by decide),word_set (validReg _ (by decide)) _,
    savedID.regKeep (by decide),bytes_mem_congr rfl⟩

end Quic.TPRead.RISCV64
