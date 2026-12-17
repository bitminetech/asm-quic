import Proofs.QuicShellBindARM64HelperBlocks

namespace Quic.ShellUDP.Bind.ARM64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}

open Quic.ShellBind (Outcome Report)

theorem bind_linux_equal : LinuxExpected := linuxTotal.equal

def points_macos (p : Key) (s : State) (w : Input) (env : Replies) :
    Point → State → Prop
  | .mode fd,t => env.socket = some fd ∧ Positioned .macos p s t 120 (started .macos) (some fd)
  | .flag fd,t => env.socket = some fd ∧ Positioned .macos p s t 164 (started .macos) (some fd) ∧
      t.mem.read64 (addr .macosArm p) = fd
  | .socket,t => Positioned .macos p s t 80 emptyReport none
  | .only fd,t => env.socket = some fd ∧ Positioned .macos p s t 204 (started .macos) (some fd)
  | .recv fd,t => env.socket = some fd ∧
    Positioned .macos p s t (if w.address.family = .ipv4 then 204 else 252) (started .macos) (some fd)
  | .send fd,t => env.socket = some fd ∧ Positioned .macos p s t 288 (started .macos) (some fd) ∧
    intAt t.mem (optPtr .macosArm p) = 4194304
  | .encode fd,t => env.socket = some fd ∧ Positioned .macos p s t 312 (started .macos) (some fd)
  | .attach fd,t => env.socket = some fd ∧ Encoded .macos p s w (started .macos) fd t
  | .name fd,t => env.socket = some fd ∧ Positioned .macos p s t 348 (started .macos) (some fd)
  | .publish fd,t => Positioned .macos p s t 376 (started .macos) (some fd) ∧
    Named .macos p w env t.mem
  | .copy fd,t => CopyStart .macos p s t w env fd 408
  | .close fd,t => env.socket = some fd ∧ Positioned .macos p s t 444 (started .macos) (some fd)
  | .done o,t => terminal_macos p s w env o t
  | _,_ => False

theorem macosFlow {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (input : Inputs .macos ((model .macos).reader s) p w)
    (grants : ShellBind.Allowed .macos w env) :
    Flow (model .macos) p s w env (points_macos p s w env) := by
  refine ⟨noRoom_macos e input,room_macos e input,?_,fun _ _ => terminalRun_macos e⟩
  intro room o fromPt toPt q t hop h
  cases hop with
  | startup win => cases win
  | mode fd _ =>
    intro qs ys post tail
    apply mode_macos (o := o) e grants h.2 h.1 qs ys post
    rintro v ⟨hv,saved⟩
    apply tail v
    split at hv
    · rename_i fail;rw [if_pos fail];exact ⟨h.1,hv⟩
    · rename_i pass;rw [if_neg pass];exact ⟨h.1,hv,saved⟩
  | flag fd _ =>
    intro qs ys post tail
    apply flag_macos (o := o) e grants h.2.1 h.1 h.2.2 qs ys post
    intro v hv
    apply tail v
    split at hv
    · rename_i fail;rw [if_pos fail];exact ⟨h.1,hv⟩
    · rename_i pass
      rw [if_neg pass]
      unfold tuning
      cases eq : w.address.family
      · exact ⟨h.1,by rw [eq,if_pos rfl];exact hv⟩
      · exact ⟨h.1,hv⟩
  | ioctl _ win => cases win
  | reset _ win => cases win
  | cleanup _ win => cases win
  | absent empty out => exact unavailable_macos e input grants h empty out
  | opened got out =>
    intro qs ys post tail
    apply socket_opened_macos e input grants h got out qs ys post
    intro v hv
    apply tail v
    exact ⟨got,hv⟩
  | only fd v6 =>
    intro qs ys post tail
    apply only_macos (o := o) e grants input v6 h.2 qs ys post
    intro v hv
    apply tail v
    split at hv
    · rename_i fail
      rw [if_pos fail]
      exact ⟨h.1,hv⟩
    · rename_i pass
      rw [if_neg pass]
      exact ⟨h.1,by rw [v6,if_neg (by decide)];exact hv⟩
  | recv fd =>
    intro qs ys post tail
    exact recv_macos (o := o) e grants input h.2 qs ys post (fun v hv => tail v ⟨h.1,hv⟩)
  | send fd =>
    intro qs ys post tail
    exact send_macos (o := o) e grants h.2.1 h.2.2 qs ys post (fun v hv => tail v ⟨h.1,hv⟩)
  | encode fd =>
    intro qs ys post tail
    exact encode_macos (o := o) (env := env) e input h.2 qs ys post (fun v hv => tail v ⟨h.1,hv⟩)
  | attach fd =>
    intro qs ys post tail
    apply attach_macos (o := o) e grants h.2 qs ys post
    intro v hv
    apply tail v
    split at hv
    · rename_i fail
      rw [if_pos fail];exact ⟨h.1,hv⟩
    · rename_i pass
      rw [if_neg pass];exact ⟨h.1,hv⟩
  | name fd =>
    intro qs ys post tail
    apply name_macos (o := o) e grants h.2 qs ys post
    rintro v ⟨hv,data⟩
    apply tail v
    split at hv
    · rename_i fail
      rw [if_pos fail];exact ⟨h.1,hv⟩
    · rename_i pass
      rw [if_neg pass];exact ⟨hv,data (Classical.byContradiction pass)⟩
  | publish fd => exact publish_macos (o := o) e input room h.1 h.2
  | copy fd => exact copy_macos (o := o) e h
  | close fd => exact retired_macos (o := o) e grants h.2 h.1

theorem macosTotal : (model .macos).Total := by
  apply complete rfl
  intro l p s w env entry
  have e : Loaded .bind .macos l p s := entry.1
  exact ⟨e.geometry,_,macosFlow e entry.2.1 entry.2.2⟩

theorem bind_macos_equal : MacosExpected := macosTotal.equal

open Quic.ShellBind (Outcome Report)

def points_windows (p : Key) (s : State) (w : Input) (env : Replies) :
    Point → State → Prop
  | .startup,t => Positioned .windows p s t 80 emptyReport none
  | .ioctl fd,t => env.socket = some fd ∧ Positioned .windows p s t 140 (started .windows) (some fd) ∧ reg t 0 = fd
  | .reset fd,t => env.socket = some fd ∧ Positioned .windows p s t 168 (started .windows) (some fd)
  | .cleanup d,t => Positioned .windows p s t 440
      {ShellBind.failure .windows env d with cleanup := 0} d
  | .socket,t => Positioned .windows p s t 88 emptyReport none
  | .only fd,t => env.socket = some fd ∧ Positioned .windows p s t 184 (started .windows) (some fd)
  | .recv fd,t => env.socket = some fd ∧
    Positioned .windows p s t (if w.address.family = .ipv4 then 184 else 232) (started .windows) (some fd)
  | .send fd,t => env.socket = some fd ∧ Positioned .windows p s t 268 (started .windows) (some fd) ∧
    intAt t.mem (optPtr .windowsArm p) = 4194304
  | .encode fd,t => env.socket = some fd ∧ Positioned .windows p s t 292 (started .windows) (some fd)
  | .attach fd,t => env.socket = some fd ∧ Encoded .windows p s w (started .windows) fd t
  | .name fd,t => env.socket = some fd ∧ Positioned .windows p s t 328 (started .windows) (some fd)
  | .publish fd,t => Positioned .windows p s t 356 (started .windows) (some fd) ∧
    Named .windows p w env t.mem
  | .copy fd,t => CopyStart .windows p s t w env fd 388
  | .close fd,t => env.socket = some fd ∧ Positioned .windows p s t 424 (started .windows) (some fd)
  | .done o,t => terminal_windows p s w env o t
  | _,_ => False

theorem windowsFlow {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (input : Inputs .windows ((model .windows).reader s) p w)
    (grants : ShellBind.Allowed .windows w env) :
    Flow (model .windows) p s w env (points_windows p s w env) := by
  refine ⟨noRoom_windows e input,room_windows e input,?_,fun _ _ => terminalRun_windows e⟩
  intro room o fromPt toPt q t hop h
  cases hop with
  | startup _ =>
    intro qs ys post tail
    apply startup_windows (o := o) e grants h qs ys post
    intro v hv
    apply tail v
    split at hv
    · rename_i fail;rw [if_pos fail];exact hv
    · rename_i pass;rw [if_neg pass];exact hv
  | mode _ mac => cases mac
  | flag _ mac => cases mac
  | ioctl fd _ =>
    intro qs ys post tail
    apply ioctl_windows (o := o) e grants h.2.1 h.2.2 qs ys post
    intro v hv
    apply tail v
    split at hv
    · rename_i fail;rw [if_pos fail];exact ⟨h.1,hv⟩
    · rename_i pass;rw [if_neg pass];exact ⟨h.1,hv⟩
  | reset fd _ =>
    intro qs ys post tail
    apply reset_windows (o := o) e grants h.2 h.1 qs ys post
    intro v hv
    apply tail v
    unfold tuning
    cases eq : w.address.family
    · exact ⟨h.1,by rw [eq,if_pos rfl];exact hv⟩
    · exact ⟨h.1,hv⟩
  | cleanup d _ => exact cleaned_windows (o := o) e grants d h
  | absent empty out => exact unavailable_windows e input grants h empty out
  | opened got out =>
    intro qs ys post tail
    apply socket_opened_windows e input grants h got out qs ys post
    intro v hv
    apply tail v
    exact ⟨got,hv⟩
  | only fd v6 =>
    intro qs ys post tail
    apply only_windows (o := o) e grants input v6 h.2 qs ys post
    intro v hv
    apply tail v
    split at hv
    · rename_i fail
      rw [if_pos fail]
      exact ⟨h.1,hv⟩
    · rename_i pass
      rw [if_neg pass]
      exact ⟨h.1,by rw [v6,if_neg (by decide)];exact hv⟩
  | recv fd =>
    intro qs ys post tail
    exact recv_windows (o := o) e grants input h.2 qs ys post (fun v hv => tail v ⟨h.1,hv⟩)
  | send fd =>
    intro qs ys post tail
    exact send_windows (o := o) e grants h.2.1 h.2.2 qs ys post (fun v hv => tail v ⟨h.1,hv⟩)
  | encode fd =>
    intro qs ys post tail
    exact encode_windows (o := o) (env := env) e input h.2 qs ys post (fun v hv => tail v ⟨h.1,hv⟩)
  | attach fd =>
    intro qs ys post tail
    apply attach_windows (o := o) e grants h.2 qs ys post
    intro v hv
    apply tail v
    split at hv
    · rename_i fail
      rw [if_pos fail];exact ⟨h.1,hv⟩
    · rename_i pass
      rw [if_neg pass];exact ⟨h.1,hv⟩
  | name fd =>
    intro qs ys post tail
    apply name_windows (o := o) e grants h.2 qs ys post
    rintro v ⟨hv,data⟩
    apply tail v
    split at hv
    · rename_i fail
      rw [if_pos fail];exact ⟨h.1,hv⟩
    · rename_i pass
      rw [if_neg pass];exact ⟨hv,data (Classical.byContradiction pass)⟩
  | publish fd => exact publish_windows (o := o) e input room h.1 h.2
  | copy fd => exact copy_windows (o := o) e h
  | close fd => exact retired_windows (o := o) e grants h.2 h.1

theorem windowsTotal : (model .windows).Total := by
  apply complete rfl
  intro l p s w env entry
  have e : Loaded .bind .windows l p s := entry.1
  exact ⟨e.geometry,_,windowsFlow e entry.2.1 entry.2.2⟩

theorem bind_windows_equal : WindowsExpected := windowsTotal.equal

end Quic.ShellUDP.Bind.ARM64.BindProof
