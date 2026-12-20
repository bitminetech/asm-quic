import Proofs.QuicTPReadRISCV64OutputRun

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



structure CommitAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (off : Nat) : Prop where
  pc : At (a := a) l s off
  sp : HasWord s 2 (a.b.fp .linuxRV)
  conn : HasWord s 9 a.b.connection
  outside : Outside a (bytes a s)
  bank : Saved .linuxRV a.b (bytes a s) (saved a.initial)

theorem CommitAt.bankKeep (h : CommitAt l a s i) (e : Loaded l a)
    (keep : ∀ v : Address, (a.b.scratch .linuxRV).Contains v → m v.toNat = bytes a s v.toNat) :
    Saved .linuxRV a.b m (saved a.initial) := by
  apply h.bank.keep _ e.geometry keep
  intro d v mem
  have eq := List.mem_map_of_mem (f := Prod.fst) mem
  simp [saved] at eq
  change d+8 ≤ 272
  omega

def tokenBitLog (b : Buffers) : List Event :=
  [⟨address b.entry 986,fetchWidth (address b.entry 986) 986,[]⟩,
   ⟨address b.entry 990,fetchWidth (address b.entry 990) 990,[]⟩]

theorem tokenBitScope (e : Loaded l a) : Scoped .linuxRV a.b (tokenBitLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 986)
    (by change 986 + _ ≤ 1088;have := (fw 986).2;omega) (fw 986).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 990)
    (by change 990 + _ ≤ 1088;have := (fw 990).2;omega) (fw 990).1 noAccess) ?_
  exact .empty


theorem tokenBit (e : Loaded l a) (c : Children RAMMachine)
    (h : PublishAt l a s 986 m q 9) :
    ∃ t, Route engine .linuxRV a.b c ((tokenBitLog a.b).map Observation.step) s t ∧
      CommitAt l a t (if q.token.isSome then 994 else 1020) ∧
      Publishing .linuxRV a.b (bytes a a.initial) m (bytes a t) q (saved a.initial) 9 := by
  obtain ⟨r0,p1⟩ := one_andi e h.pc (src := 21) (dst := 5) (by decide +kernel)
    (outputOpDecode19 s (e.controls _ h.pc.frame).2.2) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.seen 4 rfl
  let u := regStep l.actualEntry 986 s 5 (mask q.seen &&& 4)
  change At (a := a) l u 990 at p1
  have val : HasWord u 5 (mask q.seen &&& 4) := word_set (validReg _ (by decide)) _
  have r := one_branch e p1 (lhs := 5) (rhs := 0) (target := 1020)
    (by decide +kernel) (outputOpDecode20 u (e.controls _ p1.frame).2.2) .eq 30 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 986) 986 s,observe (address l.actualEntry 990) 990 u] =
      tokenBitLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append r.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [log] at path
  have run := Route.block (c := c) path (tokenBitScope e)
  have test : Quic.HeapFree.RISCV64.Condition.holds .eq (mask q.seen &&& 4) 0 =
      decide (mask q.seen &&& 4 = 0) := rfl
  rw [test] at r run
  have sp : HasWord u 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have conn : HasWord u 9 a.b.connection := h.conn.regKeep (by decide)
  have bank : Saved .linuxRV a.b (bytes a s) (saved a.initial) := by
    apply h.mem.prepared.words.saved.keep _ e.geometry h.mem.scratch
    intro d v mem
    have eq := List.mem_map_of_mem (f := Prod.fst) mem
    simp [saved] at eq
    change d+8 ≤ 272
    omega
  simp only [decide_eq_true_eq,token_test h.mem.prepared.tracked] at r run
  cases token : q.token with
  | none =>
    simp only [token,if_true] at r run
    exact ⟨_,run,⟨r.2,sp.jump,conn.jump,h.outside,bank⟩,h.mem⟩
  | some v =>
    simp only [token,Option.some_ne_none,if_false] at r run
    exact ⟨_,run,⟨r.2,sp.skip,conn.skip,h.outside,bank⟩,h.mem⟩

end Quic.TPRead.RISCV64
