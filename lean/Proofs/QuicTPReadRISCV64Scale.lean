import Proofs.QuicTPReadRISCV64BoundSites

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

open Sail.ConcurrencyInterfaceV1.PreSail

private theorem widthOfInt (x : Int) (small large : Nat) (dvd : (2 ^ small : Nat) ∣ 2 ^ large) :
    (BitVec.ofInt large x).setWidth small = BitVec.ofInt small x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have nonneg := Int.emod_nonneg x (show ((2 ^ large : Nat) : Int) ≠ 0 by
    exact_mod_cast (Nat.ne_of_gt (Nat.two_pow_pos large)))
  have smallDvd : ((2 ^ small : Nat) : Int) ∣ ((2 ^ large : Nat) : Int) := by
    obtain ⟨k, h⟩ := dvd
    exact ⟨k, by exact_mod_cast h⟩
  have key := congrArg Int.toNat (Int.emod_emod_of_dvd x smallDvd)
  rw [Int.toNat_emod (hx := nonneg) (hy := Int.natCast_nonneg _)] at key
  exact key

theorem lowMul (v w : Address) :
    mult_to_bits_half .Signed .Signed v w .Low = v * w := by
  change ((BitVec.ofInt 129 (v.toInt * w.toInt)).extractLsb' 0 128).extractLsb' 0 64 = _
  simp only [← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  rw [widthOfInt _ 128 129 (by decide), widthOfInt _ 64 128 (by decide), BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]


theorem executeMul (s : RAMMachine) (lhs rhs dst : regidx) (a b : Address)
    (left : (rX_bits lhs).run s = .ok a s)
    (right : (rX_bits rhs).run s = .ok b s)
    (t : RAMMachine) (written : (wX_bits dst (a * b)).run s = .ok () t) :
    (execute_MUL rhs lhs dst (⟨.Low, .Signed, .Signed⟩ : mul_op)).run s = .ok (.Retire_Success ()) t := by
  simp only [execute_MUL, run_bind, left, right, run_pure]
  erw [lowMul, written]
  rfl

theorem one_mul {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .MUL (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), ⟨.Low, .Signed, .Signed⟩)) :
    let t := regStep load.actualEntry off s dst (x * y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact executeMul _ _ _ _ _ _
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right) _ (xregWrite _ dst writes _)

theorem one_slli {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (known : ReadableReg src) (writes : WritesReg dst) (allow : duringCall (xreg dst)) (v : Address) (has : HasWord s src v)
    (imm : BitVec 6)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .SHIFTIOP (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .SLLI)) :
    Runs a [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v <<< imm.toNat)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v <<< imm.toNat)) (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  have r1 := stage_reads load.actualEntry off src _ known has
  simp only [execute_SHIFTIOP,run_bind,r1,run_pure]
  have count : Sail.BitVec.extractLsb imm ((↑Functions.log2_xlen : Int) - 1).toNat 0 = imm :=
    BitVec.extractLsb'_eq_self
  rw [count]
  erw [show Sail.shift_bits_left v imm = v <<< imm.toNat from rfl]
  rw [xregWrite _ dst writes]
  rfl

def skipUniLog (b : Buffers) : List Event :=
  [⟨address b.entry 486,fetchWidth (address b.entry 486) 486,[]⟩]

theorem skipUniScope (e : Loaded l a) : Scoped .linuxRV a.b (skipUniLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 486)
    (by change 486 + _ ≤ 1088;have := (fw 486).2;omega) (fw 486).1 noAccess) ?_
  exact .empty

def scaleDelayLog (b : Buffers) : List Event :=
  [⟨address b.entry 516,fetchWidth (address b.entry 516) 516,[]⟩,
   ⟨address b.entry 520,fetchWidth (address b.entry 520) 520,[]⟩]

theorem scaleDelayScope (e : Loaded l a) : Scoped .linuxRV a.b (scaleDelayLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 516)
    (by change 516 + _ ≤ 1088;have := (fw 516).2;omega) (fw 516).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 520)
    (by change 520 + _ ≤ 1088;have := (fw 520).2;omega) (fw 520).1 noAccess) ?_
  exact .empty

theorem skipUni (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 486 cur wire q) (next : HasWord s 24 last) :
    ∃ t, Route engine .linuxRV a.b c ((skipUniLog a.b).map Observation.step) s t ∧
      LoopAt l a t 872 cur wire q ∧ HasWord t 24 last := by
  obtain ⟨r,pc⟩ := one_jal e h.pc (dest := 872) (by decide +kernel)
    (boundOpDecode14 s (e.controls _ h.pc.frame).2.1) 386 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 486) 486 s] = skipUniLog a.b := by
    rw [← e.located.entry];rfl
  rw [log] at r
  exact ⟨_,.block r.path (skipUniScope e),h.jump pc,next.jump⟩

theorem scaleDelay (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 516 cur wire q) (next : HasWord s 24 last) (val : HasWord s 11 (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine .linuxRV a.b c ((scaleDelayLog a.b).map Observation.step) s t ∧
      LoopAt l a t 524 cur wire q ∧ HasWord t 24 last ∧
      HasWord t 11 (BitVec.ofNat 64 (n.val * 1000)) := by
  obtain ⟨r0,p1⟩ := one_reg e h.pc (n := 5) (by decide +kernel)
    (boundOpDecode15 s (e.controls _ h.pc.frame).2.2) (validReg _ (by decide)) 1000
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 516 s 5 1000
  change At (a := a) l u 520 at p1
  have factor : HasWord u 5 1000 := word_set (validReg _ (by decide)) _
  obtain ⟨_,_,_,_,_,cfi,mul,zmmul⟩ := e.live u p1.frame.platform
  obtain ⟨r1,p2⟩ := one_mul e p1 (lhs := 11) (rhs := 5) (dst := 11)
    (by decide +kernel) (boundOpDecode16 u cfi mul zmmul)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (val.regKeep (by decide)) factor rfl
  have path := r0.path.append r1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  have log : [observe (address l.actualEntry 516) 516 s,observe (address l.actualEntry 520) 520 u] =
      scaleDelayLog a.b := by rw [← e.located.entry];rfl
  rw [log] at path
  rw [BitVec.ofNat_mul]
  exact ⟨_,.block path (scaleDelayScope e),
    ⟨p2,(h.sp.regKeep (by decide)).regKeep (by decide),(h.conn.regKeep (by decide)).regKeep (by decide),
      (h.cursor.regKeep (by decide)).regKeep (by decide),(h.stop.regKeep (by decide)).regKeep (by decide),
      (h.seen.regKeep (by decide)).regKeep (by decide),h.mem⟩,(next.regKeep (by decide)).regKeep (by decide),
    word_set (validReg _ (by decide)) _⟩

end Quic.TPRead.RISCV64
