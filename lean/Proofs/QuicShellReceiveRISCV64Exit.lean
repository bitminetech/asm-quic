import Proofs.QuicShellReceiveRISCV64Capacity
import Proofs.QuicShellReceiveJournal

noncomputable section
namespace Quic.ShellUDP.Receive.RISCV64.ReceiveProof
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

variable {env : ShellReceive.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellReceive (Input Datagram)
open Quic.ShellSockaddr.RISCV64 (read)
variable {w : Input} {past : Prefix} {off i : Nat} {fd : Word}
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (attempts growth)

theorem exit_linux (e : Loaded c l p s)
    (h : LoopState c p s w past i off 178 u)
    (all : attempts p.extent w env = past) (pos : off = w.offset+w.used+growth past) :
    Executes (engine c p env) p.ret u [] (finishPlan p .linuxRV)
      ((model c).Post p s w env) := by
  obtain ⟨run,f⟩ := step178 (env := env) e h.toAt
  have code := updateHit p u 178 2 .x10 0 (by decide)
  obtain ⟨v,tail,out,back,abi,status,mem⟩ := epilogue (env := env) e f code
  have same : (model c).reader v = (model c).reader u :=
    congrArg (fun bytes => (model c).reader {u with mem := bytes}) mem
  apply (run.append tail).thenRun (ys := [])
  refine .done back ⟨abi,⟨out.stable.resident,out.frame⟩,?_⟩
  exact Journal.output (model := model c) (s := s) (u := v) (by rw [same];exact h.log)
    status all pos

theorem room_linux (e : Loaded c l p s)
    (input : Inputs (platform .linuxRV) ((model c).reader s) p w)
    {outer : Bool} (h : Cursor c p s w past i off outer u)
    (hit : w.sockets[i]? = some fd) (fit : off+2112 ≤ p.extent) :
    ∃ t, Segment (engine c p env) p.ret u (enter .linuxRV p i w.sockets.length outer) t ∧
      Space c p s w past i off fd t := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
  cases outer with
  | false =>
    exact space_linux e ⟨h.toLoopState,h.selected rfl fd hit⟩ fit
  | true =>
    obtain ⟨v,test,a⟩ := liveTest_linux (env := env) e input h.toLoopState lt
    obtain ⟨z,sel,b⟩ := select_linux (env := env) e input a hit
    obtain ⟨t,room,k⟩ := space_linux (env := env) e b fit
    simp only [enter,lt,↓reduceIte]
    exact ⟨t,test.append (sel.append room),k⟩

theorem stop_linux (e : Loaded c l p s)
    (input : Inputs (platform .linuxRV) ((model c).reader s) p w)
    {outer : Bool} (h : Cursor c p s w past i off outer u)
    (all : attempts p.extent w env = past) (pos : off = w.offset+w.used+growth past)
    (stop : (outer = true ∧ i = w.sockets.length) ∨
      (i < w.sockets.length ∧ ¬ off+2112 ≤ p.extent)) :
    Executes (engine c p env) p.ret u [] (enter .linuxRV p i w.sockets.length outer ++ finishPlan p .linuxRV)
      ((model c).Post p s w env) := by
  rcases stop with ⟨rfl,eq⟩ | ⟨lt,fit⟩
  · obtain ⟨v,test,a⟩ := endTest_linux (env := env) e input h.toLoopState eq
    have notlt : ¬ i < w.sockets.length := by omega
    simp only [enter,notlt,↓reduceIte,List.append_nil]
    exact test.thenRun (exit_linux e a all pos)
  have hit := List.getElem?_eq_getElem lt
  cases outer with
  | false =>
    have picked : Selected c p s w past i off w.sockets[i] u :=
      ⟨h.toLoopState,h.selected rfl _ hit⟩
    obtain ⟨v,run,a⟩ := full_linux (env := env) e picked fit
    exact run.thenRun (exit_linux e a all pos)
  | true =>
    obtain ⟨v,test,a⟩ := liveTest_linux (env := env) e input h.toLoopState lt
    obtain ⟨z,sel,b⟩ := select_linux (env := env) e input a hit
    obtain ⟨t,room,k⟩ := full_linux (env := env) e b fit
    simp only [enter,lt,↓reduceIte]
    exact (test.append (sel.append room)).thenRun (exit_linux e k all pos)

end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
