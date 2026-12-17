import Proofs.QuicShellBindRISCV64Draft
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
variable {r : Report} {d : Option Word} {loc : Nat} {q : Query}

open Quic.ShellSockaddr.RISCV64 (read)

structure Resumed (c : Layout) (p : Key) (s t : RAMMachine) (loc : Nat) (r : Report)
    (d : Option Word) (env : Replies) (q : Query) : Prop
    extends Positioned c p s t loc r d where
  returned : ∃ v, t.regs.get? .x10 = some v ∧
    Returned .linuxRV p env v (fun x => read t (c.physical x))
      (fun x => (mappedBytes (c.snapshot t) x 2).zeroExtend 64)
      (fun x => (mappedBytes (c.snapshot t) x 4).zeroExtend 64) q

theorem Reply.plain (e : Loaded c l p s) (h : Positioned c p s u loc r d)
    (plain : Plain q) (answer : Reply c p env q u t) :
    Resumed c p s t (loc+4) r d env q := by
  obtain ⟨v,pc,hpc,regs,returned⟩ := answer.registers
  have eq := Option.some.inj (hpc.symm.trans h.pc)
  subst pc
  have same (j : Nat) : t.mem[j]? = u.mem[j]? := by
    apply answer.outside
    rintro x ⟨a,hit,_⟩
    exact False.elim (plain.noWrites _ _ _ hit)
  let next := plus p.entry loc + 4
  have ft := ((h.toSaved.putReg .x10 v (by decide)).putReg .nextPC next (by decide)).putReg .PC next (by decide)
  have saved : Saved c p s t 13 := by
    refine ⟨⟨?_,?_,h.stable.resident.trans answer.retains⟩,?_,?_⟩
    · rw [regs];exact ft.stable.controls
    · exact fun j hj => (same j).trans (h.stable.protectedBytes j hj)
    · intro j hj k hk
      rw [same];exact h.saved j hj k hk
    · exact fun x hx => (same _).trans (h.frame x hx)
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
    Draft.stack e h.draft (fun _ _ => same _)⟩,v,?_,returned⟩
  · rw [regs,read_put]
    exact congrArg some (advancePC p.entry loc 4)
  · rw [regs]
    exact (read_put_other _ .PC .x10 _ (by decide)).trans
      ((read_put_other _ .nextPC .x10 _ (by decide)).trans (read_put _ _ _))

theorem kernel (e : Loaded c l p s) (grants : ShellBind.Allowed .linux w env)
    (h : Positioned c p s t loc r d) (site : loc ∈ offsets) (trap : loc ∈ traps .bind)
    (plain : Plain q) (ready : Ready c p t .kernel q) :
    Block (model c) p t env q [.native (some ⟨plus p.entry loc,4,[]⟩) .kernel q]
      (fun u => Resumed c p s u (loc+4) r d env q) := by
  intro cs ys post tail
  refine Executes.invoke (eng := engine c p env) (ev := some ⟨plus p.entry loc,4,[]⟩)
    (port := .kernel) (xs := ys) (localPC e site h.pc)
    (syscall e h.stable h.pc trap) ready (possible plain grants t _ h.pc) ?_
  exact fun u rep => tail u (Reply.plain e h plain rep)

end Quic.ShellUDP.Bind.RISCV64.BindProof
