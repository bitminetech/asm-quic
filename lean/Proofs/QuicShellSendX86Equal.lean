import Proofs.QuicShellSendX86Provider
import Proofs.QuicShellSendCursor

namespace Quic.ShellUDP.X86_64.SendProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellSend (Input Row Packet occupied)
variable {w : Input}


def linuxPoints (p : Key) (s : Cpu) (w : Input) :
    Send.Points Cpu where
  cursor := Cursor .linux p s w
  selected := fun off next => Picked .linux p s w off next 50
  found := Found .linux p s w
  encoded := Encoded .linux p s w
  sent := fun next => LoopState .linux p s w next 120

theorem linuxFlow {l : Load .linuxX86} (e : Loaded .send .linux l p s)
    (input : Send.Inputs (platform .linuxX86) ((model .linux).reader s) p w) :
    Send.Flow (model .linux) p s w (linuxPoints p s w) := by
  refine ⟨start_linux e input,fun _ h => exit_linux e h,header_linux e input,
    socket_linux e input,?_,?_,fun n _ h => back_linux e n h⟩
  · intro off next d fd u h size fits pk hit cs ys post tail
    obtain ⟨t,steps,enter⟩ := call_linux e input h hit
    have lim := input.bound
    rw [List.append_assoc]
    exact steps.thenRun (adapter e enter pk (by omega) cs ys post tail)
  · intro off next d fd u h small size fits pk hit
    have lim := input.bound
    obtain ⟨t,steps,ready⟩ := prepare_linux e input h small (by omega) pk hit
    intro q cs ys post tail
    rw [List.append_assoc]
    exact steps.thenRun (provider_linux e ready cs ys post tail)

theorem linuxTotal : (model .linux).Total := by
  apply Send.Flow.total rfl
  intro l p s w h input
  have entry : Loaded .send .linux l p s := h
  exact ⟨entry.geometry,_,linuxFlow entry input⟩

theorem send_linux_equal : LinuxExpected := linuxTotal.equal


def macosPoints (p : Key) (s : Cpu) (w : Input) :
    Send.Points Cpu where
  cursor := Cursor .macos p s w
  selected := fun off next => Picked .macos p s w off next 50
  found := Found .macos p s w
  encoded := Encoded .macos p s w
  sent := fun next => LoopState .macos p s w next 117

theorem macosFlow {l : Load .macosX86} (e : Loaded .send .macos l p s)
    (input : Send.Inputs (platform .macosX86) ((model .macos).reader s) p w) :
    Send.Flow (model .macos) p s w (macosPoints p s w) := by
  refine ⟨start_macos e input,fun _ h => exit_macos e h,header_macos e input,
    socket_macos e input,?_,?_,fun n _ h => back_macos e n h⟩
  · intro off next d fd u h size fits pk hit cs ys post tail
    obtain ⟨t,steps,enter⟩ := call_macos e input h hit
    have lim := input.bound
    rw [List.append_assoc]
    exact steps.thenRun (adapter e enter pk (by omega) cs ys post tail)
  · intro off next d fd u h small size fits pk hit
    have lim := input.bound
    obtain ⟨t,steps,ready⟩ := prepare_macos e input h small (by omega) pk hit
    intro q cs ys post tail
    rw [List.append_assoc]
    exact steps.thenRun (provider_macos e ready cs ys post tail)

theorem macosTotal : (model .macos).Total := by
  apply Send.Flow.total rfl
  intro l p s w h input
  have entry : Loaded .send .macos l p s := h
  exact ⟨entry.geometry,_,macosFlow entry input⟩

theorem send_macos_equal : MacosExpected := macosTotal.equal


def windowsPoints (p : Key) (s : Cpu) (w : Input) :
    Send.Points Cpu where
  cursor := Cursor .windows p s w
  selected := fun off next => Picked .windows p s w off next 50
  found := Found .windows p s w
  encoded := Encoded .windows p s w
  sent := fun next => LoopState .windows p s w next 117

theorem windowsFlow {l : Load .windowsX86} (e : Loaded .send .windows l p s)
    (input : Send.Inputs (platform .windowsX86) ((model .windows).reader s) p w) :
    Send.Flow (model .windows) p s w (windowsPoints p s w) := by
  refine ⟨start_windows e input,fun _ h => exit_windows e h,header_windows e input,
    socket_windows e input,?_,?_,fun n _ h => back_windows e n h⟩
  · intro off next d fd u h size fits pk hit cs ys post tail
    obtain ⟨t,steps,enter⟩ := call_windows e input h hit
    have lim := input.bound
    rw [List.append_assoc]
    exact steps.thenRun (adapter e enter pk (by omega) cs ys post tail)
  · intro off next d fd u h small size fits pk hit
    have lim := input.bound
    obtain ⟨t,steps,ready⟩ := prepare_windows e input h small (by omega) pk hit
    intro q cs ys post tail
    rw [List.append_assoc]
    exact steps.thenRun (provider_windows e ready cs ys post tail)

theorem windowsTotal : (model .windows).Total := by
  apply Send.Flow.total rfl
  intro l p s w h input
  have entry : Loaded .send .windows l p s := h
  exact ⟨entry.geometry,_,windowsFlow entry input⟩

theorem send_windows_equal : WindowsExpected := windowsTotal.equal

end Quic.ShellUDP.X86_64.SendProof
