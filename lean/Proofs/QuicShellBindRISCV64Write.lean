import Proofs.QuicShellBindRISCV64Field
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
variable {r : Report} {d : Option Word}

theorem step306 (e : Loaded c l p s) (f : At c p s t 13 306)
    (src : t.regs.get? .x19 = some p.list) (v : Word) (value : t.regs.get? .x20 = some v) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 306 4 (.store 8 8)]
      (emit c p t 306 8 v) ∧ At c p s (emit c p t 306 8 v) 13 310 := by
  refine emitTrace (n := 1) e f (by decide) (by decide) (by decide) 8 (r 20) (r 19) v p.list
    (decoded306 e f) rfl (read19 _ _ ((read_put_other _ .nextPC .x19 _ (by decide)).trans src))
    (read20 _ _ ((read_put_other _ .nextPC .x20 _ (by decide)).trans value)) ?_
  simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 306 (by decide)]
  change (do let x ← t.regs.get? .x19
             pure (⟨plus p.entry 306,4,[(.write,x+8,8)]⟩ : Event)) = _
  rw [src];rfl

theorem store_handle_linux (e : Loaded c l p s) (h : Positioned c p s u 306 r (some fd))
    :
    ∃ t, Segment (engine c p env) p.ret u [cpu .bind .linuxRV p 306 4 (.store 8 8)] t ∧
      Positioned c p s t 310 {r with handle := fd} (some fd) := by
  obtain ⟨run,after⟩ := step306 (env := env) e h.toAt h.output fd (h.handle fd rfl)
  refine ⟨_,run,after,⟨(emitOther c p u 306 8 fd .x9 (by decide) (by decide)).trans h.ctx,
    (emitOther c p u 306 8 fd .x18 (by decide) (by decide)).trans h.input,
    (emitOther c p u 306 8 fd .x19 (by decide) (by decide)).trans h.output,
    (fun f hf => (emitOther c p u 306 8 fd .x20 (by decide) (by decide)).trans (h.handle f hf)),
    ?_⟩⟩
  exact Draft.handleWrite h.draft (emitField e u (n := 1) (by decide) 306 fd)

theorem step320 (e : Loaded c l p s) (f : At c p s t 13 320)
    (src : t.regs.get? .x19 = some p.list) (v : Word) (value : t.regs.get? .x10 = some v) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 320 4 (.store 16 8)]
      (emit c p t 320 16 v) ∧ At c p s (emit c p t 320 16 v) 13 324 := by
  refine emitTrace (n := 2) e f (by decide) (by decide) (by decide) 16 (r 10) (r 19) v p.list
    (decoded320 e f) rfl (read19 _ _ ((read_put_other _ .nextPC .x19 _ (by decide)).trans src))
    (read10 _ _ ((read_put_other _ .nextPC .x10 _ (by decide)).trans value)) ?_
  simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 320 (by decide)]
  change (do let x ← t.regs.get? .x19
             pure (⟨plus p.entry 320,4,[(.write,x+16,8)]⟩ : Event)) = _
  rw [src];rfl

theorem store_close_linux (e : Loaded c l p s) (h : Positioned c p s u 320 r d)
    (v : Word) (hv : u.regs.get? .x10 = some v) :
    ∃ t, Segment (engine c p env) p.ret u [cpu .bind .linuxRV p 320 4 (.store 16 8)] t ∧
      Positioned c p s t 324 {r with close := v} d := by
  obtain ⟨run,after⟩ := step320 (env := env) e h.toAt h.output v hv
  refine ⟨_,run,after,⟨(emitOther c p u 320 16 v .x9 (by decide) (by decide)).trans h.ctx,
    (emitOther c p u 320 16 v .x18 (by decide) (by decide)).trans h.input,
    (emitOther c p u 320 16 v .x19 (by decide) (by decide)).trans h.output,
    (fun f hf => (emitOther c p u 320 16 v .x20 (by decide) (by decide)).trans (h.handle f hf)),
    ?_⟩⟩
  exact Draft.closeWrite h.draft (emitField e u (n := 2) (by decide) 320 v)


end Quic.ShellUDP.Bind.RISCV64.BindProof
