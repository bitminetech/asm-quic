import Proofs.QuicShellBindRISCV64Possible
import Proofs.QuicShellBindFlow

noncomputable section
namespace Quic.ShellUDP.Bind.RISCV64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  read5 read6 read9 read10 read11 read18 write5 write6 write9 write10 write11 write18
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {env : ShellBind.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellBind (Input Replies)
variable {w : Input} {i off : Nat} {fd : Word}

open Quic.ShellBind (Report)
open Quic.ShellSockaddr (Family)
variable {r : Report} {d : Option Word} {loc : Nat} {f : Family}

theorem nameWrites (e : Loaded c l p s) (x : Word)
    (h : physicalWrites c p (.provider (.name fd f 32)) x) :
    c.frame.Contains x ∧ c.stack.toNat + 112 ≤ x.toNat := by
  obtain ⟨v,h,rfl⟩ := h
  have hit : ∃ j, 112 ≤ j ∧ j < 160 ∧ v = plus (p.frame .bind .linuxRV) j := by
    rcases h with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · exact ⟨112 + i,by omega,by omega,Bind.plus_add _ 112 i⟩
    · exact ⟨144 + i,by omega,by omega,Bind.plus_add _ 144 i⟩
  obtain ⟨j,low,high,rfl⟩ := hit
  rw [e.native.stackMap j high]
  constructor
  · exact offset_in e.stackValid (show inside c.frame c.stack 160 from
      ⟨Nat.le_refl _,Nat.le_refl _⟩) high
  · rw [physicalAddr e high];omega

theorem Reply.name (e : Loaded c l p s) (h : Positioned c p s u loc r d)
    (answer : Reply c p env (.provider (.name fd f 32)) u t) :
    Resumed c p s t (loc+4) r d env (.provider (.name fd f 32)) := by
  obtain ⟨v,pc,hpc,regs,returned⟩ := answer.registers
  have eq := Option.some.inj (hpc.symm.trans h.pc)
  subst pc
  have same (x : Word) (hx : ¬ c.frame.Contains x) : t.mem[x.toNat]? = u.mem[x.toNat]? := by
    apply answer.outside
    intro y hy eq
    exact hx (by rw [BitVec.eq_of_toNat_eq eq];exact (nameWrites e _ hy).1)
  let next := plus p.entry loc + 4
  have ft := ((h.toSaved.putReg .x10 v (by decide)).putReg .nextPC next (by decide)).putReg .PC next (by decide)
  have saved : Saved c p s t 13 := by
    refine ⟨⟨?_,?_,h.stable.resident.trans answer.retains⟩,?_,?_⟩
    · rw [regs];exact ft.stable.controls
    · intro j hj
      refine Eq.trans (answer.outside j ?_) (h.stable.protectedBytes j hj)
      intro x hx eq
      exact e.stackSafe x (nameWrites e _ hx).1 (eq ▸ hj)
    · intro j hj k hk
      refine Eq.trans (answer.outside _ ?_) (h.saved j hj k hk)
      intro x hx eq
      have lo := (nameWrites e x hx).2
      change (plus c.stack (8 * j) + BitVec.ofNat 64 k).toNat = _ at eq
      rw [Bind.plus_add,physicalAddr e (by omega)] at eq
      omega
    · exact fun x hx => (same x (fun hit => hx (.inl hit))).trans (h.frame x hx)
  have keep (a : Register) (x : a ≠ .PC) (y : a ≠ .nextPC) (z : a ≠ .x10) :
      t.regs.get? a = u.regs.get? a := by
    rw [regs]
    exact (read_put_other _ .PC _ _ x).trans
      ((read_put_other _ .nextPC _ _ y).trans (read_put_other _ .x10 _ _ z))
  refine ⟨⟨⟨saved,?_,(keep _ (by decide) (by decide) (by decide)).trans h.sp⟩,
    (keep _ (by decide) (by decide) (by decide)).trans h.ctx,
    (keep _ (by decide) (by decide) (by decide)).trans h.input,
    (keep _ (by decide) (by decide) (by decide)).trans h.output,
    fun fd hd => (keep _ (by decide) (by decide) (by decide)).trans (h.handle fd hd),
    Draft.stack e h.draft same⟩,v,?_,returned⟩
  · rw [regs,read_put]
    exact congrArg some (advancePC p.entry loc 4)
  · rw [regs]
    exact (read_put_other _ .PC .x10 _ (by decide)).trans
      ((read_put_other _ .nextPC .x10 _ (by decide)).trans (read_put _ _ _))

theorem kernelName (e : Loaded c l p s)
    (h : Positioned c p s t loc r d) (site : loc ∈ offsets) (trap : loc ∈ traps .bind)
    (ready : Ready c p t .kernel (.provider (.name fd f 32))) :
    Block (model c) p t env (.provider (.name fd f 32)) [.native (some ⟨plus p.entry loc,4,[]⟩) .kernel (.provider (.name fd f 32))]
      (fun u => Resumed c p s u (loc+4) r d env (.provider (.name fd f 32))) := by
  intro cs ys post tail
  refine Executes.invoke (eng := engine c p env) (ev := some ⟨plus p.entry loc,4,[]⟩)
    (port := .kernel) (xs := ys) (localPC e site h.pc)
    (syscall e h.stable h.pc trap) ready (namePossible (env := env) e t _ h.pc fd f) ?_
  exact fun u rep => tail u (Reply.name e h rep)


end Quic.ShellUDP.Bind.RISCV64.BindProof
