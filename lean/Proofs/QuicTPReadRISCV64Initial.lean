import Proofs.QuicTPReadRISCV64Guard

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

private abbrev rr : BitVec 5 → regidx := .Regidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}


theorem andReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .AND).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x &&& y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_and {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .AND)) :
    let t := regStep load.actualEntry off s dst (x &&& y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact andReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)

theorem initial876 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 876).run s = .ok (.C_LUI (8, rr 5)) s := by
  change (encdec_compressed_backwards 0x62a1).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem initial878 (s : RAMMachine)
    (cfi : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 878).run s = .ok (.RTYPE (rr 5, rr 21, rr 5, .AND)) s := by
  change (encdec_backwards 0x005af2b3).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled, hartSupports, run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,cfi,↓run_bind, ↓run_pure, ↓run_map, decodedReg, ↓reduceIte]
  all_goals rfl

theorem initial882 (s : RAMMachine)
    (cfi : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 882).run s = .ok (.BTYPE (172, rr 0, rr 5, .BEQ)) s := by
  change (encdec_backwards 0x0a028663).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled, hartSupports, run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,cfi,↓run_bind, ↓run_pure, ↓run_map, decodedReg, ↓reduceIte]
  all_goals rfl

def initialLog (b : Buffers) : List Event :=
  [⟨address b.entry 876,fetchWidth (address b.entry 876) 876,[]⟩,
   ⟨address b.entry 878,fetchWidth (address b.entry 878) 878,[]⟩,
   ⟨address b.entry 882,fetchWidth (address b.entry 882) 882,[]⟩]

theorem LoopAt.skip {d off next : Nat} {cur : Address} {q : Pending} {wire : Wire}
    {base : Address} (h : LoopAt l a s d cur wire q)
    (pc : At (a := a) l (skipStep base off s) next) :
    LoopAt l a (skipStep base off s) next cur wire q :=
  ⟨pc,h.sp.skip,h.conn.skip,h.cursor.skip,h.stop.skip,h.seen.skip,h.mem⟩

theorem LoopAt.jump {d off next : Nat} {cur : Address} {q : Pending} {wire : Wire}
    {base dest : Address} (h : LoopAt l a s d cur wire q)
    (pc : At (a := a) l (jumpStep base off s dest) next) :
    LoopAt l a (jumpStep base off s dest) next cur wire q :=
  ⟨pc,h.sp.jump,h.conn.jump,h.cursor.jump,h.stop.jump,h.seen.jump,h.mem⟩

theorem initialGuard {cur : Address} {q : Pending} (e : Loaded l a)
    (h : LoopAt l a s 876 cur [] q) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c ((initialLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if 15 ∈ q.seen then 886 else 1054) cur [] q := by
  obtain ⟨r0,p1⟩ := one_reg e h.pc (n := 5) (by decide +kernel)
    (initial876 s (e.controls _ h.pc.frame).2.1) (validReg _ (by decide)) 32768
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 876 s 5 32768
  change At (a := a) l u 878 at p1
  have v : HasWord u 5 32768 := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_and e p1 (s := u) (lhs := 21) (rhs := 5) (dst := 5) (by decide +kernel)
    (initial878 u (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (h.seen.regKeep (dst := 5) (by decide)) v rfl
  let t := regStep l.actualEntry 878 u 5 (mask q.seen &&& bit 15)
  change At (a := a) l t 882 at p2
  have w : HasWord t 5 (mask q.seen &&& bit 15) := word_set (validReg _ (by decide)) _
  obtain ⟨r2,p3⟩ := one_branch e p2 (lhs := 5) (rhs := 0) (target := 1054)
    (by decide +kernel) (initial882 t (e.controls _ p2.frame).2.2) .eq 172 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) w rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have path := (r0.path.append r1.path).append r2.path
  have log : [observe (address l.actualEntry 876) 876 s] ++
      [observe (address l.actualEntry 878) 878 u] ++ [observe (address l.actualEntry 882) 882 t] =
      initialLog a.b := by
    rw [initialLog,e.located.entry];rfl
  rw [log] at path
  have scope : Scoped .linuxRV a.b (initialLog a.b) := by
    have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
      unfold fetchWidth
      split <;> decide
    refine Scoped.cons (e.geometry.observed (d := 876)
      (by change 876 + _ ≤ 1088;have := (fw 876).2;omega) (fw 876).1 noAccess) ?_
    refine Scoped.cons (e.geometry.observed (d := 878)
      (by change 878 + _ ≤ 1088;have := (fw 878).2;omega) (fw 878).1 noAccess) ?_
    refine Scoped.cons (e.geometry.observed (d := 882)
      (by change 882 + _ ≤ 1088;have := (fw 882).2;omega) (fw 882).1 noAccess) ?_
    exact .empty
  have kept : LoopAt l a t 882 cur [] q :=
    ⟨p2,(h.sp.regKeep (dst := 5) (by decide)).regKeep (dst := 5) (by decide),
      (h.conn.regKeep (dst := 5) (by decide)).regKeep (dst := 5) (by decide),
      (h.cursor.regKeep (dst := 5) (by decide)).regKeep (dst := 5) (by decide),
      (h.stop.regKeep (dst := 5) (by decide)).regKeep (dst := 5) (by decide),
      (h.seen.regKeep (dst := 5) (by decide)).regKeep (dst := 5) (by decide),h.mem⟩
  refine ⟨_,.block path scope,?_⟩
  by_cases ok : 15 ∈ q.seen <;>
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,test_mask _ 15 (by decide),
      ok,not_true_eq_false,not_false_eq_true,if_true,if_false] at p3 ⊢
  · exact kept.skip p3
  · exact kept.jump p3

end Quic.TPRead.RISCV64
