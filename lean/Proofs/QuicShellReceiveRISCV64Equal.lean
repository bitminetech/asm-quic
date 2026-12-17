import Proofs.QuicShellReceiveRISCV64Return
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

def linuxPoints (c : Layout) (p : Key) (s : RAMMachine) (w : Input) : Points RAMMachine where
  cursor := Cursor c p s w
  space := fun past i off fd t => Space c p s w past i off fd t ∧ w.sockets[i]? = some fd
  reply := Responded c p s w
  decoded := Decoded c p s w

theorem linuxFlow {l : Load .linuxRV} (e : Loaded c l p s)
    (input : Inputs (platform .linuxRV) ((model c).reader s) p w) :
    Flow (model c) p s w env (linuxPoints c p s w) := by
  refine ⟨start_linux e input,fun _ _ _ _ _ h => stop_linux e input h,?_,?_,
    fun _ _ _ _ _ h => failed_linux e h,?_,fun _ _ _ _ _ _ h => back_linux e h⟩
  · intro past i off outer u fd h hit fit
    obtain ⟨t,steps,space⟩ := room_linux (env := env) e input h hit fit
    exact ⟨t,steps,space,hit⟩
  · intro past i off fd u k h q cs ys post tail
    obtain ⟨t,steps,ready⟩ := prepare_linux (env := env) e h.1 h.2 k
    rw [List.append_assoc]
    exact steps.thenRun (provider_linux e ready cs ys post tail)
  · intro past i off fd d u h q cs ys post tail
    obtain ⟨t,result,payload⟩ := payload_linux (env := env) e h
    obtain ⟨v,writes,args⟩ := publish_linux (env := env) e payload
    obtain ⟨z,edge,entry⟩ := call_linux (env := env) e args
    rw [List.append_assoc]
    exact ((result.append writes).append edge).thenRun (adapter e entry cs ys post tail)

theorem linuxTotal (c : Layout) : (model c).Total := by
  apply Flow.total rfl
  intro l p s w env h
  have entry : Loaded c l p s := h.1
  exact ⟨entry.geometry,_,linuxFlow entry h.2⟩

theorem receive_linux_equal : LinuxExpected := fun c => (linuxTotal c).equal


end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
