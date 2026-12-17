import Proofs.QuicShellBindRISCV64Begin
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

open Quic.ShellSockaddr.RISCV64 (read)

theorem inRange {v a : Address} {n : Nat} (h : (Region.mk a n).Contains v) :
    ∃ i < n, v = plus a i := by
  change a.toNat ≤ v.toNat ∧ v.toNat < a.toNat + n at h
  refine ⟨v.toNat - a.toNat,by omega,?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [plus,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem reportByte (e : Loaded c l p s) (hi : i < 40) :
    (c.report p).Contains (plus (c.physical p.list) i) := by
  have h := offset_in e.native.eventsValid (inside_offset e.native.eventsValid
    (d := 0) (w := 40) (show 0+40 ≤ 40 by decide) (by decide)) hi
  simpa [plus,Layout.report] using h

theorem outsideFrame (e : Loaded c l p s) (v : Address)
    (hit : (p.buffer .bind).Contains v ∨ p.part.Contains v) :
    ¬ c.frame.Contains (c.physical v) := by
  rcases hit with h|h
  · obtain ⟨i,hi,rfl⟩ := inRange (a := p.arg) (n := 176) h
    rw [e.contextMap _ hi]
    exact e.contextFrame _ (contextByte e hi)
  · obtain ⟨i,hi,rfl⟩ := inRange (a := p.list) (n := 40) h
    rw [e.native.linear _ hi]
    exact e.native.apart _ (reportByte e hi)

theorem full_linux {l : Load .linuxRV} (e : Loaded c l p s)
    (input : Inputs (platform .linuxRV) ((model c).reader s) p w)
    (full : 4 ≤ w.sockets.length) :
    Executes (engine c p env) p.ret s (script w (ShellBind.attempt (platform .linuxRV) w env))
      ((model c).actions p w env) ((model c).Post p s w env) := by
  obtain ⟨u,head,h⟩ := begin_linux (env := env) e input true (decide_eq_true full)
  obtain ⟨v,tail,saved,back,abi,code,mem⟩ := epilogue (env := env) e h.toAt h.status
  have post : (model c).Post p s w env v := by
    refine ⟨abi,?_,?_⟩
    · exact ⟨saved.stable.resident,saved.frame⟩
    · constructor
      · simpa [ShellBind.result,ShellBind.attempt,full,ShellBind.finish] using
          (show (model c).status v = some 1 from code)
      · simp only [ShellBind.result,ShellBind.attempt,if_pos full,ShellBind.finish,Published]
        intro x hit
        change read v (c.physical x) = read s (c.physical x)
        unfold Quic.ShellSockaddr.RISCV64.read
        rw [mem,h.untouched _ (outsideFrame e x hit)]
  have run : Segment (engine c p env) p.ret s (beginPlan p .linuxRV ++ finishPlan p .linuxRV) v :=
    head.append tail
  have path : (model c).actions p w env = beginPlan p .linuxRV ++ finishPlan p .linuxRV := by
    change plan .linuxRV p w.sockets.length w.address.family
      (script w (ShellBind.attempt (platform .linuxRV) w env))
      (ShellBind.attempt (platform .linuxRV) w env).outcome = _
    simp [ShellBind.attempt,full,plan,script,finalStatus]
  rw [path,ShellBind.attempt,if_pos full]
  apply run.thenRun (ys := [])
  exact .done back post


end Quic.ShellUDP.Bind.RISCV64.BindProof
