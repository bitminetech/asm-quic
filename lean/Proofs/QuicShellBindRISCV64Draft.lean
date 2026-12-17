import Proofs.QuicShellBindDraft
import Proofs.QuicShellBindRISCV64Plain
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

theorem Draft.stack (e : Loaded c l p s)
    (h : Draft p ((model c).reader s) ((model c).reader t) r)
    (fr : ∀ x, ¬ c.frame.Contains x → u.mem[x.toNat]? = t.mem[x.toNat]?) :
    Draft p ((model c).reader s) ((model c).reader u) r := by
  have keep (n : Nat) (hn : n < 5) :
      ((model c).reader u).word (plus p.list (8 * n)) =
      ((model c).reader t).word (plus p.list (8 * n)) := by
    apply congrArg some
    apply wordCongr
    intro i hi
    rw [e.native.linear _ (by omega)]
    exact fr _ (e.native.apart _ (slotByte e hn hi))
  have zero := keep 0 (by decide)
  rw [show plus p.list (8 * 0) = p.list by simp [plus]] at zero
  refine ⟨?_,zero.trans h.pending,(keep 1 (by decide)).trans h.handle,
    (keep 2 (by decide)).trans h.close,(keep 3 (by decide)).trans h.cleanup,
    (keep 4 (by decide)).trans h.acquired⟩
  intro v hv
  refine Eq.trans ?_ (h.context v hv)
  change read u _ = read t _
  unfold Quic.ShellSockaddr.RISCV64.read
  rw [fr _ (outsideFrame e v (.inl hv))]

theorem Filling.draft (e : Loaded c l p s) (h : Filling c p s t 5) :
    Draft p ((model c).reader s) ((model c).reader t) emptyReport := by
  have field (n : Nat) (hn : n < 5) :
      ((model c).reader t).word (plus p.list (8 * n)) = some (if n < 2 then -1 else 0) := by
    apply congrArg some
    change word t (c.physical (plus p.list (8 * n))) = _
    rw [e.native.linear _ (by omega)]
    exact h.slots n hn
  have zero := field 0 (by decide)
  rw [show plus p.list (8 * 0) = p.list by simp [plus]] at zero
  refine ⟨?_,zero,field 1 (by decide),field 2 (by decide),
    field 3 (by decide),field 4 (by decide)⟩
  intro v hv
  obtain ⟨i,hi,rfl⟩ := inRange (a := p.arg) (n := 176) hv
  change read t _ = read s _
  unfold Quic.ShellSockaddr.RISCV64.read
  rw [e.contextMap _ hi,h.context _ (contextByte e hi)]

structure Kept (c : Layout) (p : Key) (s t : RAMMachine) (r : Report) (d : Option Word) : Prop where
  ctx : t.regs.get? .x9 = some p.arg
  input : t.regs.get? .x18 = some p.input
  output : t.regs.get? .x19 = some p.list
  handle : ∀ fd, d = some fd → t.regs.get? .x20 = some fd
  draft : Draft p ((model c).reader s) ((model c).reader t) r

structure Positioned (c : Layout) (p : Key) (s t : RAMMachine) (loc : Nat) (r : Report) (d : Option Word) : Prop
    extends At c p s t 13 loc, Kept c p s t r d where

theorem Cleared.positioned (e : Loaded c l p s) (h : Cleared c p s t loc) :
    Positioned c p s t loc emptyReport none :=
  ⟨h.toAt,⟨h.ctx,h.input,h.output,(fun _ he => by cases he),
    Filling.draft e h.filled⟩⟩

theorem room_linux (e : Loaded c l p s)
    (input : Inputs (platform .linuxRV) ((model c).reader s) p w)
    (room : w.sockets.length < 4) :
    ∃ t, Segment (engine c p env) p.ret s
        (beginPlan p .linuxRV ++ initializePlan p .linuxRV) t ∧
      Positioned c p s t 68 emptyReport none := by
  obtain ⟨u,start,h⟩ := begin_linux (env := env) e input false (decide_eq_false (Nat.not_le.mpr room))
  obtain ⟨t,init,ready⟩ := clear_linux (env := env) e h
  exact ⟨t,start.append init,ready.positioned e⟩

end Quic.ShellUDP.Bind.RISCV64.BindProof
