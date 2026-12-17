import Proofs.QuicShellSendRISCV64Provider
import Proofs.QuicShellSendCursor

noncomputable section
namespace Quic.ShellUDP.RISCV64.SendProof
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

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellSend (Input Row Packet occupied)
variable {w : Input}
set_option linter.unusedSimpArgs false


def linuxPoints (c : Layout) (p : Key) (s : RAMMachine) (w : Input) :
    Send.Points RAMMachine where
  cursor := Cursor c p s w
  selected := fun off next => Picked c p s w off next 68
  found := Found c p s w
  encoded := Encoded c p s w
  sent := fun next => LoopState c p s w next 132

theorem linuxFlow (e : Loaded c l p s)
    (input : Send.Inputs (platform .linuxRV) ((model c).reader s) p w) :
    Send.Flow (model c) p s w (linuxPoints c p s w) := by
  refine ⟨start_linux e input,fun _ h => exit_linux e h,header_linux e input,
    socket_linux e input,?_,?_,fun n _ h => back_linux e n h⟩
  · intro off next d fd u h size fits pk hit cs ys post tail
    obtain ⟨t,steps,enter⟩ := call_linux e input h hit
    have lim := input.bound
    rw [List.append_assoc]
    exact steps.thenRun (adapter e enter pk (by omega) cs ys post tail)
  · intro off next d fd u h small size fits pk hit
    have lim := input.bound
    obtain ⟨t,steps,ready⟩ := prepare_linux e h small (by omega) pk
    intro q cs ys post tail
    rw [List.append_assoc]
    exact steps.thenRun (provider_linux e ready cs ys post tail)

theorem linuxTotal (c : Layout) : (model c).Total := by
  apply Send.Flow.total rfl
  intro l p s w h input
  have entry : Loaded c l p s := h
  exact ⟨entry.geometry,_,linuxFlow entry input⟩

theorem send_linux_equal : LinuxExpected := fun c => (linuxTotal c).equal

end Quic.ShellUDP.RISCV64.SendProof
