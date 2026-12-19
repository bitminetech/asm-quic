import Proofs.QuicTPReadRISCV64FinalChecks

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

variable {q : Pending}

set_option linter.unusedSimpArgs false

private abbrev rr : BitVec 5 → regidx := .Regidx
private abbrev cr : BitVec 3 → cregidx := .Cregidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl


open Quic.HeapAlloc (readLE)
theorem endRoleOpDecode0 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 886).run s = .ok (.LOAD (16,rr 9,rr 5,false,8)) s := by
  change (encdec_backwards 0x0104b283).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem endRoleOpDecode1 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 890).run s = .ok (.BTYPE (38,rr 0,rr 5,.BNE)) s := by
  change (encdec_backwards 0x02029363).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

def finalRoleLog (b : Buffers) : List Event :=
  [⟨address b.entry 886,fetchWidth (address b.entry 886) 886,[(.read,b.connection+16,8)]⟩,
   ⟨address b.entry 890,fetchWidth (address b.entry 890) 890,[]⟩]

theorem finalRoleScope (e : Loaded l a) : Scoped .linuxRV a.b (finalRoleLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 886)
    (by change 886 + _ ≤ 1088;have := (fw 886).2;omega) (fw 886).1 (singleAccess
      (x := (.read,a.b.connection+16,8))
      (show reads .linuxRV a.b (a.b.connection+16) 8 from
        .inl (g.connectionRead (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 890)
    (by change 890 + _ ≤ 1088;have := (fw 890).2;omega) (fw 890).1 noAccess) ?_
  exact .empty

theorem finalRoleCheck (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 886 cur [] q) :
    ∃ t, Route engine .linuxRV a.b c ((finalRoleLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if (context (view (bytes a a.initial) a.b.connection)).server = false then 894 else 928) cur [] q := by
  have g := e.geometry
  obtain ⟨r0,p1⟩ := one_load8 e h.pc (src := 9) (dst := 5) (by decide +kernel)
    (endRoleOpDecode0 s (e.controls _ h.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.conn 16 rfl
    (a.b.connection+16) rfl
    ⟨by decide,g.connectionAligned (d := 16) (by decide) (by decide),
      .inl (g.connectionRead (d := 16) (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [mappedWord (show (a.b.connection+16).toNat+8 ≤ 2^64 from g.connectionFit (d := 16) (by decide)) rfl,h.mem.roleWord g e.valid] at r0 p1
  let u := regStep l.actualEntry 886 s 5 (BitVec.ofNat 64 (context (view (bytes a a.initial) a.b.connection)).server.toNat)
  have val : HasWord u 5 (BitVec.ofNat 64 (context (view (bytes a a.initial) a.b.connection)).server.toNat) := word_set (validReg _ (by decide)) _
  have stage : LoopAt l a u 890 cur [] q :=
    ⟨p1,h.sp.regKeep (by decide),h.conn.regKeep (by decide),h.cursor.regKeep (by decide),
      h.stop.regKeep (by decide),h.seen.regKeep (by decide),h.mem⟩
  have conn : reg s .x9 = a.b.connection := by
    have conn := h.conn
    change s.regs.get? .x9 = some a.b.connection at conn
    simp [reg,conn]
  have r := one_branch e stage.pc (lhs := 5) (rhs := 0) (target := 928)
    (by decide +kernel) (endRoleOpDecode1 u (e.controls _ stage.pc.frame).2.2) .ne 38 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 886) 886 s,observe (address l.actualEntry 890) 890 u] =
      finalRoleLog a.b := by
    rw [← e.located.entry]
    change ([⟨address a.b.entry 886,fetchWidth (address a.b.entry 886) 886,[(.read,reg s .x9+16,8)]⟩,
      ⟨address a.b.entry 890,fetchWidth (address a.b.entry 890) 890,[]⟩] : List Event) = _
    rw [conn];rfl
  have path := r0.path.append r.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [log] at path
  have run := Route.block (c := c) path (finalRoleScope e)
  have cond : Quic.HeapFree.RISCV64.Condition.holds .ne (BitVec.ofNat 64 (context (view (bytes a a.initial) a.b.connection)).server.toNat) 0 =
      decide (¬ ((context (view (bytes a a.initial) a.b.connection)).server = false)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,ne_eq,roleZero]
  rw [cond] at r run
  by_cases ok : (context (view (bytes a a.initial) a.b.connection)).server = false
  · have good : ¬ ¬ ((context (view (bytes a a.initial) a.b.connection)).server = false) := fun bad => bad ok
    simp only [decide_eq_true_eq,if_neg good,if_pos ok] at r run ⊢
    exact ⟨_,run,stage.skip r.2⟩
  · simp only [decide_eq_true_eq,if_pos ok,if_neg ok] at r run ⊢
    exact ⟨_,run,stage.jump r.2⟩



theorem endRetryOpDecode0 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 902).run s = .ok (.LOAD (72,rr 9,rr 5,false,8)) s := by
  change (encdec_backwards 0x0484b283).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem endRetryOpDecode1 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 906).run s = .ok (.C_LI (1,rr 31)) s := by
  change (encdec_compressed_backwards 0x4f85).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem endRetryOpDecode2 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 908).run s = .ok (.C_SLLI (11,rr 31)) s := by
  change (encdec_compressed_backwards 0x0fae).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem endRetryOpDecode3 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 910).run s = .ok (.RTYPE (rr 31,rr 5,rr 5,.AND)) s := by
  change (encdec_backwards 0x01f2f2b3).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem endRetryOpDecode4 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 914).run s = .ok (.BTYPE (14,rr 0,rr 5,.BEQ)) s := by
  change (encdec_backwards 0x00028763).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

def finalRetryLog (b : Buffers) : List Event :=
  [⟨address b.entry 902,fetchWidth (address b.entry 902) 902,[(.read,b.connection+72,8)]⟩,
   ⟨address b.entry 906,fetchWidth (address b.entry 906) 906,[]⟩,
   ⟨address b.entry 908,fetchWidth (address b.entry 908) 908,[]⟩,
   ⟨address b.entry 910,fetchWidth (address b.entry 910) 910,[]⟩,
   ⟨address b.entry 914,fetchWidth (address b.entry 914) 914,[]⟩]

theorem finalRetryScope (e : Loaded l a) : Scoped .linuxRV a.b (finalRetryLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 902)
    (by change 902 + _ ≤ 1088;have := (fw 902).2;omega) (fw 902).1 (singleAccess
      (x := (.read,a.b.connection+72,8))
      (show reads .linuxRV a.b (a.b.connection+72) 8 from
        .inl (g.connectionRead (d := 72) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 906)
    (by change 906 + _ ≤ 1088;have := (fw 906).2;omega) (fw 906).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 908)
    (by change 908 + _ ≤ 1088;have := (fw 908).2;omega) (fw 908).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 910)
    (by change 910 + _ ≤ 1088;have := (fw 910).2;omega) (fw 910).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 914)
    (by change 914 + _ ≤ 1088;have := (fw 914).2;omega) (fw 914).1 noAccess) ?_
  exact .empty

theorem finalRetryCheck (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 902 cur [] q) :
    ∃ t, Route engine .linuxRV a.b c ((finalRetryLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if (context (view (bytes a a.initial) a.b.connection)).retried = false then 928 else 918) cur [] q := by
  have g := e.geometry
  obtain ⟨r0,p1⟩ := one_load8 e h.pc (src := 9) (dst := 5) (by decide +kernel)
    (endRetryOpDecode0 s (e.controls _ h.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.conn 72 rfl
    (a.b.connection+72) rfl
    ⟨by decide,g.connectionAligned (d := 72) (by decide) (by decide),
      .inl (g.connectionRead (d := 72) (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [mappedWord (show (a.b.connection+72).toNat+8 ≤ 2^64 from g.connectionFit (d := 72) (by decide)) rfl,show wordAt (bytes a s) (a.b.connection+72) = BitVec.ofNat 64 (readLE (view (bytes a a.initial) a.b.connection) 72 8) from h.mem.connectionWord g (d := 72) (by decide)] at r0 p1
  let flags := BitVec.ofNat 64 (readLE (view (bytes a a.initial) a.b.connection) 72 8)
  let u := regStep l.actualEntry 902 s 5 flags
  change At (a := a) l u 906 at p1
  have val : HasWord u 5 flags := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_reg e p1 (n := 31) (by decide +kernel)
    (endRetryOpDecode1 u (e.controls _ p1.frame).2.1) (validReg _ (by decide)) 1
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let w := regStep l.actualEntry 906 u 31 1
  change At (a := a) l w 908 at p2
  have one : HasWord w 31 1 := word_set (validReg _ (by decide)) _
  obtain ⟨r2,p3⟩ := one_slli e p2 (src := 31) (dst := 31) (by decide +kernel)
    (endRetryOpDecode2 w (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 1 one 11 rfl
  let v := regStep l.actualEntry 908 w 31 2048
  change At (a := a) l v 910 at p3
  have factor : HasWord v 31 2048 := word_set (validReg _ (by decide)) _
  have live : HasWord v 5 flags := (val.regKeep (dst := 31) (by decide)).regKeep (by decide)
  obtain ⟨r3,p4⟩ := one_and e p3 (s := v) (lhs := 5) (rhs := 31) (dst := 5) (by decide +kernel)
    (endRetryOpDecode3 v (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ live factor rfl
  let y := regStep l.actualEntry 910 v 5 (flags &&& 2048)
  change At (a := a) l y 914 at p4
  have result : HasWord y 5 (flags &&& 2048) := word_set (validReg _ (by decide)) _
  obtain ⟨r4,p5⟩ := one_branch e p4 (lhs := 5) (rhs := 0) (target := 928)
    (by decide +kernel) (endRetryOpDecode4 y (e.controls _ p4.frame).2.2) .eq 14 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) result rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have conn : reg s .x9 = a.b.connection := by
    have conn := h.conn
    change s.regs.get? .x9 = some a.b.connection at conn
    simp [reg,conn]
  have log : [observe (address l.actualEntry 902) 902 s,
      observe (address l.actualEntry 906) 906 u,
      observe (address l.actualEntry 908) 908 w,
      observe (address l.actualEntry 910) 910 v,
      observe (address l.actualEntry 914) 914 y] = finalRetryLog a.b := by
    rw [← e.located.entry]
    change ([⟨address a.b.entry 902,fetchWidth (address a.b.entry 902) 902,[(.read,reg s .x9+72,8)]⟩,
      ⟨address a.b.entry 906,fetchWidth (address a.b.entry 906) 906,[]⟩,
      ⟨address a.b.entry 908,fetchWidth (address a.b.entry 908) 908,[]⟩,
      ⟨address a.b.entry 910,fetchWidth (address a.b.entry 910) 910,[]⟩,
      ⟨address a.b.entry 914,fetchWidth (address a.b.entry 914) 914,[]⟩] : List Event) = _
    rw [conn];rfl
  have path := (((r0.path.append r1.path).append r2.path).append r3.path).append r4.path
  change Path engine .linuxRV a.b [_,_,_,_,_] s _ at path
  rw [log] at path
  have run := Route.block (c := c) path (finalRetryScope e)
  have stage : LoopAt l a y 914 cur [] q :=
    ⟨p4,((((h.sp.regKeep (dst := 5) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 5) (by decide)),
      ((((h.conn.regKeep (dst := 5) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 5) (by decide)),
      ((((h.cursor.regKeep (dst := 5) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 5) (by decide)),
      ((((h.stop.regKeep (dst := 5) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 5) (by decide)),
      ((((h.seen.regKeep (dst := 5) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 5) (by decide)),h.mem⟩
  by_cases reject : (context (view (bytes a a.initial) a.b.connection)).retried = false <;>
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,flags,retryClear,
      reject,if_true] at p5 run ⊢
  · exact ⟨_,run,stage.jump p5⟩
  · exact ⟨_,run,stage.skip p5⟩


end Quic.TPRead.RISCV64
