import Proofs.QuicShellReceiveARM64Return
import Proofs.QuicShellReceiveJournal

namespace Quic.ShellUDP.Receive.ARM64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

def linuxPoints (p : Key) (s : State) (w : Input) : Points State where
  cursor := Cursor .linux p s w
  space := fun past i off fd t => Space .linux p s w past i off fd t ∧ w.sockets[i]? = some fd
  reply := Responded .linux p s w
  decoded := Decoded .linux p s w

theorem linuxFlow {l : Load .linuxArm} (e : Loaded .receive .linux l p s)
    (input : Inputs (platform .linuxArm) ((model .linux).reader s) p w) :
    Flow (model .linux) p s w env (linuxPoints p s w) := by
  refine ⟨start_linux e input,fun _ _ _ _ _ h => stop_linux e input h,?_,?_,
    fun _ _ _ _ _ h => failed_linux e h,?_,fun _ _ _ _ _ _ h => back_linux e h⟩
  · intro past i off outer u fd h hit fit
    obtain ⟨t,steps,space⟩ := room_linux (env := env) e input h hit fit
    exact ⟨t,steps,space,hit⟩
  · intro past i off fd u k h q cs ys post tail
    obtain ⟨t,steps,ready⟩ := prepare_linux (env := env) e input h.1 h.2 k
    rw [List.append_assoc]
    exact steps.thenRun (provider_linux e ready cs ys post tail)
  · intro past i off fd d u h q cs ys post tail
    obtain ⟨t,result,payload⟩ := payload_linux (env := env) e h
    obtain ⟨v,writes,args⟩ := publish_linux (env := env) e payload
    obtain ⟨z,edge,entry⟩ := call_linux (env := env) e args
    rw [List.append_assoc]
    exact ((result.append writes).append edge).thenRun (adapter e entry cs ys post tail)

theorem linuxTotal : (model .linux).Total := by
  apply Flow.total rfl
  intro l p s w env h
  have entry : Loaded .receive .linux l p s := h.1
  exact ⟨entry.geometry,_,linuxFlow entry h.2⟩

theorem receive_linux_equal : LinuxExpected := linuxTotal.equal


def macosPoints (p : Key) (s : State) (w : Input) : Points State where
  cursor := Cursor .macos p s w
  space := fun past i off fd t => Space .macos p s w past i off fd t ∧ w.sockets[i]? = some fd
  reply := Responded .macos p s w
  decoded := Decoded .macos p s w

theorem macosFlow {l : Load .macosArm} (e : Loaded .receive .macos l p s)
    (input : Inputs (platform .macosArm) ((model .macos).reader s) p w) :
    Flow (model .macos) p s w env (macosPoints p s w) := by
  refine ⟨start_macos e input,fun _ _ _ _ _ h => stop_macos e input h,?_,?_,
    fun _ _ _ _ _ h => failed_macos e h,?_,fun _ _ _ _ _ _ h => back_macos e h⟩
  · intro past i off outer u fd h hit fit
    obtain ⟨t,steps,space⟩ := room_macos (env := env) e input h hit fit
    exact ⟨t,steps,space,hit⟩
  · intro past i off fd u k h q cs ys post tail
    obtain ⟨t,steps,ready⟩ := prepare_macos (env := env) e input h.1 h.2 k
    rw [List.append_assoc]
    exact steps.thenRun (provider_macos e ready cs ys post tail)
  · intro past i off fd d u h q cs ys post tail
    obtain ⟨t,result,payload⟩ := payload_macos (env := env) e h
    obtain ⟨v,writes,args⟩ := publish_macos (env := env) e payload
    obtain ⟨z,edge,entry⟩ := call_macos (env := env) e args
    rw [List.append_assoc]
    exact ((result.append writes).append edge).thenRun (adapter e entry cs ys post tail)

theorem macosTotal : (model .macos).Total := by
  apply Flow.total rfl
  intro l p s w env h
  have entry : Loaded .receive .macos l p s := h.1
  exact ⟨entry.geometry,_,macosFlow entry h.2⟩

theorem receive_macos_equal : MacosExpected := macosTotal.equal


def windowsPoints (p : Key) (s : State) (w : Input) : Points State where
  cursor := Cursor .windows p s w
  space := fun past i off fd t => Space .windows p s w past i off fd t ∧ w.sockets[i]? = some fd
  reply := Responded .windows p s w
  decoded := Decoded .windows p s w

theorem windowsFlow {l : Load .windowsArm} (e : Loaded .receive .windows l p s)
    (input : Inputs (platform .windowsArm) ((model .windows).reader s) p w) :
    Flow (model .windows) p s w env (windowsPoints p s w) := by
  refine ⟨start_windows e input,fun _ _ _ _ _ h => stop_windows e input h,?_,?_,
    fun _ _ _ _ _ h => failed_windows e h,?_,fun _ _ _ _ _ _ h => back_windows e h⟩
  · intro past i off outer u fd h hit fit
    obtain ⟨t,steps,space⟩ := room_windows (env := env) e input h hit fit
    exact ⟨t,steps,space,hit⟩
  · intro past i off fd u k h q cs ys post tail
    obtain ⟨t,steps,ready⟩ := prepare_windows (env := env) e input h.1 h.2 k
    rw [List.append_assoc]
    exact steps.thenRun (provider_windows e ready cs ys post tail)
  · intro past i off fd d u h q cs ys post tail
    obtain ⟨t,result,payload⟩ := payload_windows (env := env) e h
    obtain ⟨v,writes,args⟩ := publish_windows (env := env) e payload
    obtain ⟨z,edge,entry⟩ := call_windows (env := env) e args
    rw [List.append_assoc]
    exact ((result.append writes).append edge).thenRun (adapter e entry cs ys post tail)

theorem windowsTotal : (model .windows).Total := by
  apply Flow.total rfl
  intro l p s w env h
  have entry : Loaded .receive .windows l p s := h.1
  exact ⟨entry.geometry,_,windowsFlow entry h.2⟩

theorem receive_windows_equal : WindowsExpected := windowsTotal.equal


end Quic.ShellUDP.Receive.ARM64.ReceiveProof
