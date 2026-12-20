import Proofs.QuicTPReadRISCV64FinalRole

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


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

set_option linter.unusedSimpArgs false

private abbrev rr : BitVec 5 → regidx := .Regidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

theorem retryID918 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 918).run s = .ok (.C_LUI (16, rr 5)) s := by
  change (encdec_compressed_backwards 0x62c1).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem retryID920 (s : RAMMachine)
    (cfi : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 920).run s = .ok (.RTYPE (rr 5, rr 21, rr 5, .AND)) s := by
  change (encdec_backwards 0x005af2b3).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled, hartSupports, run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,cfi,↓run_bind, ↓run_pure, ↓run_map, decodedReg, ↓reduceIte]
  all_goals rfl

theorem retryID924 (s : RAMMachine)
    (cfi : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 924).run s = .ok (.BTYPE (130, rr 0, rr 5, .BEQ)) s := by
  change (encdec_backwards 0x08028163).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled, hartSupports, run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,cfi,↓run_bind, ↓run_pure, ↓run_map, decodedReg, ↓reduceIte]
  all_goals rfl

def retryIDLog (b : Buffers) : List Event :=
  [⟨address b.entry 918,fetchWidth (address b.entry 918) 918,[]⟩,
   ⟨address b.entry 920,fetchWidth (address b.entry 920) 920,[]⟩,
   ⟨address b.entry 924,fetchWidth (address b.entry 924) 924,[]⟩]

theorem retryIDGuard (e : Loaded l a)
    (h : LoopAt l a s 918 cur [] q) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c ((retryIDLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if 16 ∈ q.seen then 928 else 1054) cur [] q := by
  obtain ⟨r0,p1⟩ := one_reg e h.pc (n := 5) (by decide +kernel)
    (retryID918 s (e.controls _ h.pc.frame).2.1) (validReg _ (by decide)) 65536
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 918 s 5 65536
  change At (a := a) l u 920 at p1
  have v : HasWord u 5 65536 := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_and e p1 (s := u) (lhs := 21) (rhs := 5) (dst := 5) (by decide +kernel)
    (retryID920 u (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (h.seen.regKeep (dst := 5) (by decide)) v rfl
  let t := regStep l.actualEntry 920 u 5 (mask q.seen &&& bit 16)
  change At (a := a) l t 924 at p2
  have w : HasWord t 5 (mask q.seen &&& bit 16) := word_set (validReg _ (by decide)) _
  obtain ⟨r2,p3⟩ := one_branch e p2 (lhs := 5) (rhs := 0) (target := 1054)
    (by decide +kernel) (retryID924 t (e.controls _ p2.frame).2.2) .eq 130 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) w rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have path := (r0.path.append r1.path).append r2.path
  have log : [observe (address l.actualEntry 918) 918 s] ++
      [observe (address l.actualEntry 920) 920 u] ++ [observe (address l.actualEntry 924) 924 t] =
      retryIDLog a.b := by
    rw [retryIDLog,e.located.entry];rfl
  rw [log] at path
  have scope : Scoped .linuxRV a.b (retryIDLog a.b) := by
    have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
      unfold fetchWidth
      split <;> decide
    refine Scoped.cons (e.geometry.observed (d := 918)
      (by change 918 + _ ≤ 1088;have := (fw 918).2;omega) (fw 918).1 noAccess) ?_
    refine Scoped.cons (e.geometry.observed (d := 920)
      (by change 920 + _ ≤ 1088;have := (fw 920).2;omega) (fw 920).1 noAccess) ?_
    refine Scoped.cons (e.geometry.observed (d := 924)
      (by change 924 + _ ≤ 1088;have := (fw 924).2;omega) (fw 924).1 noAccess) ?_
    exact .empty
  have kept : LoopAt l a t 924 cur [] q :=
    ⟨p2,(h.sp.regKeep (dst := 5) (by decide)).regKeep (dst := 5) (by decide),
      (h.conn.regKeep (dst := 5) (by decide)).regKeep (dst := 5) (by decide),
      (h.cursor.regKeep (dst := 5) (by decide)).regKeep (dst := 5) (by decide),
      (h.stop.regKeep (dst := 5) (by decide)).regKeep (dst := 5) (by decide),
      (h.seen.regKeep (dst := 5) (by decide)).regKeep (dst := 5) (by decide),h.mem⟩
  refine ⟨_,.block path scope,?_⟩
  by_cases ok : 16 ∈ q.seen <;>
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,test_mask _ 16 (by decide),
      ok,not_true_eq_false,not_false_eq_true,if_true,if_false] at p3 ⊢
  · exact kept.skip p3
  · exact kept.jump p3

theorem endIdOpDecode0 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 894).run s = .ok (.ITYPE (1,rr 21,rr 5,.ANDI)) s := by
  change (encdec_backwards 0x001af293).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem endIdOpDecode1 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 898).run s = .ok (.BTYPE (156,rr 0,rr 5,.BEQ)) s := by
  change (encdec_backwards 0x08028e63).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

def odcidLog (b : Buffers) : List Event :=
  [⟨address b.entry 894,fetchWidth (address b.entry 894) 894,[]⟩,
   ⟨address b.entry 898,fetchWidth (address b.entry 898) 898,[]⟩]

theorem odcidScope (e : Loaded l a) : Scoped .linuxRV a.b (odcidLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 894)
    (by change 894 + _ ≤ 1088;have := (fw 894).2;omega) (fw 894).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 898)
    (by change 898 + _ ≤ 1088;have := (fw 898).2;omega) (fw 898).1 noAccess) ?_
  exact .empty

theorem odcidGuard (e : Loaded l a)
    (h : LoopAt l a s 894 cur [] q) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c ((odcidLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if 0 ∈ q.seen then 902 else 1054) cur [] q := by
  obtain ⟨r1,p2⟩ := one_andi e h.pc (src := 21) (dst := 5) (by decide +kernel)
    (endIdOpDecode0 s (e.controls _ h.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.seen 1 rfl
  let t := regStep l.actualEntry 894 s 5 (mask q.seen &&& bit 0)
  change At (a := a) l t 898 at p2
  have w : HasWord t 5 (mask q.seen &&& bit 0) := word_set (validReg _ (by decide)) _
  obtain ⟨r2,p3⟩ := one_branch e p2 (lhs := 5) (rhs := 0) (target := 1054)
    (by decide +kernel) (endIdOpDecode1 t (e.controls _ p2.frame).2.2) .eq 156 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) w rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have path := r1.path.append r2.path
  have log : [observe (address l.actualEntry 894) 894 s] ++ [observe (address l.actualEntry 898) 898 t] =
      odcidLog a.b := by rw [odcidLog,e.located.entry];rfl
  rw [log] at path
  have kept : LoopAt l a t 898 cur [] q :=
    ⟨p2,h.sp.regKeep (by decide),h.conn.regKeep (by decide),h.cursor.regKeep (by decide),
      h.stop.regKeep (by decide),h.seen.regKeep (by decide),h.mem⟩
  refine ⟨_,.block path (odcidScope e),?_⟩
  by_cases ok : 0 ∈ q.seen <;>
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,test_mask _ 0 (by decide),
      ok,not_true_eq_false,not_false_eq_true,if_true,if_false] at p3 ⊢
  · exact kept.skip p3
  · exact kept.jump p3

end Quic.TPRead.RISCV64
