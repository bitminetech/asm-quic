import Proofs.QuicOnClientHelloRISCV64SuiteMatchSites

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)

open Quic.OnEE (word_read)

variable {cur last mask : Address} {xs ys : Wire}

def cipherLog (b : Buffers) : List Event :=
  [⟨address b.entry 284,fetchWidth (address b.entry 284) 284,[]⟩,
   ⟨address b.entry 286,fetchWidth (address b.entry 286) 286,[]⟩,
   ⟨address b.entry 290,fetchWidth (address b.entry 290) 290,[]⟩]

theorem cipherScope (e : Loaded l a) : Scoped .linuxRV a.b (cipherLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 284)
    (by change 284 + _ ≤ 1482;have := (fw 284).2;omega) (fw 284).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 286)
    (by change 286 + _ ≤ 1482;have := (fw 286).2;omega) (fw 286).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 290)
    (by change 290 + _ ≤ 1482;have := (fw 290).2;omega) (fw 290).1 noAccess) ?_
  exact .empty

theorem compareSuite (e : Loaded l a) (c : Children RAMMachine) {n : Nat}
    (h : SuiteAt l a s cur last xs ys mask 284) (value : HasWord s 11 (BitVec.ofNat 64 n))
    (bound : n < 65536) :
    ∃ t, Route engine .linuxRV a.b c ((cipherLog a.b).map Observation.step) s t ∧
      SuiteAt l a t cur last xs ys mask (if n = 4865 then 294 else 224) := by
  have eq : BitVec.ofNat 64 n = (4865 : Address) ↔ n = 4865 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := h.exit.pc
  obtain ⟨mv,ip⟩ := one_reg e p0 (n := 5) (by decide +kernel)
    (inst284 s (e.controls _ p0.frame).2.1) (validReg _ (by decide)) 4096
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let i := regStep l.actualEntry 284 s 5 4096
  change At (a := a) l i 286 at ip
  have top : HasWord i 5 4096 := word_set (validReg _ (by decide)) _
  obtain ⟨r0,p1⟩ := one_addi e ip (src := 5) (dst := 5) (by decide +kernel)
    (inst286 i (e.controls _ ip.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ top 769 rfl
  let u := regStep l.actualEntry 286 i 5 4865
  change At (a := a) l u 290 at p1
  have ref : HasWord u 5 4865 := word_set (validReg _ (by decide)) _
  have cmp := one_branch e p1 (lhs := 11) (rhs := 5) (target := 224)
    (by decide +kernel) (inst290 u (e.controls _ p1.frame).2.2) .ne (-66) _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    ((value.regKeep (by decide)).regKeep (by decide)) ref rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 284) 284 s,observe (address l.actualEntry 286) 286 i,observe (address l.actualEntry 290) 290 u] =
      cipherLog a.b := by rw [← e.located.entry];rfl
  have path := mv.path.append (r0.path.append cmp.1.path)
  change Path engine .linuxRV a.b [_,_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (cipherScope e)
  have w2 : HasWord u 2 (a.b.fp .linuxRV) := (h.exit.sp.regKeep (by decide)).regKeep (by decide)
  have w9 : HasWord u 9 a.b.connection := (h.conn.regKeep (by decide)).regKeep (by decide)
  have w20 : HasWord u 20 a.b.stop := (h.limit.regKeep (by decide)).regKeep (by decide)
  have w26 : HasWord u 26 a.b.work := (h.work.regKeep (by decide)).regKeep (by decide)
  have w18 : HasWord u 18 a.b.tls := (h.tls.regKeep (by decide)).regKeep (by decide)
  have w25 : HasWord u 25 a.b.stateBase := (h.base.regKeep (by decide)).regKeep (by decide)
  have w22 : HasWord u 22 0 := (h.key.regKeep (by decide)).regKeep (by decide)
  have w24 : HasWord u 24 0 := (h.group.regKeep (by decide)).regKeep (by decide)
  have w21 : HasWord u 21 mask := (h.flags.regKeep (by decide)).regKeep (by decide)
  have w10 : HasWord u 10 cur := (h.cursor.regKeep (by decide)).regKeep (by decide)
  have w19 : HasWord u 19 last := (h.bound.regKeep (by decide)).regKeep (by decide)
  have w23 : HasWord u 23 last := (h.savedEnd.regKeep (by decide)).regKeep (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,Ne,eq] at cmp run
  by_cases same : n = 4865
  · simp only [if_pos same,if_neg (show ¬ n ≠ 4865 from fun bad => bad same)] at cmp run ⊢
    exact ⟨_,run,⟨cmp.2,w2.skip,h.exit.bank⟩,h.outside,h.window,w9.skip,w20.skip,w26.skip,w18.skip,w25.skip,w22.skip,w24.skip,w21.skip,w10.skip,w19.skip,w23.skip⟩
  · simp only [if_neg same,if_pos same] at cmp run ⊢
    exact ⟨_,run,⟨cmp.2,w2.jump,h.exit.bank⟩,h.outside,h.window,w9.jump,w20.jump,w26.jump,w18.jump,w25.jump,w22.jump,w24.jump,w21.jump,w10.jump,w19.jump,w23.jump⟩

end Quic.OnClientHello.RISCV64
