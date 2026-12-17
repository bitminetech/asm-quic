import Proofs.QuicShellBindARM64Publish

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

def points_linux (p : Key) (s : State) (w : Input) (env : Replies) :
    Point → State → Prop
  | .socket,t => Positioned .linux p s t 80 emptyReport none
  | .only fd,t => env.socket = some fd ∧ Positioned .linux p s t 132 (started .linux) (some fd)
  | .recv fd,t => env.socket = some fd ∧
    Positioned .linux p s t (if w.address.family = .ipv4 then 132 else 184) (started .linux) (some fd)
  | .send fd,t => env.socket = some fd ∧ Positioned .linux p s t 220 (started .linux) (some fd) ∧
    intAt t.mem (optPtr .linuxArm p) = 4194304
  | .encode fd,t => env.socket = some fd ∧ Positioned .linux p s t 248 (started .linux) (some fd)
  | .attach fd,t => env.socket = some fd ∧ Encoded .linux p s w (started .linux) fd t
  | .name fd,t => env.socket = some fd ∧ Positioned .linux p s t 292 (started .linux) (some fd)
  | .publish fd,t => Positioned .linux p s t 328 (started .linux) (some fd) ∧
    Named .linux p w env t.mem
  | .copy fd,t => CopyStart .linux p s t w env fd 360
  | .close fd,t => env.socket = some fd ∧ Positioned .linux p s t 396 (started .linux) (some fd)
  | .done o,t => terminal_linux p s w env o t
  | _,_ => False

theorem linuxFlow {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (input : Inputs .linux ((model .linux).reader s) p w)
    (grants : ShellBind.Allowed .linux w env) :
    Flow (model .linux) p s w env (points_linux p s w env) := by
  refine ⟨noRoom_linux e input,room_linux e input,?_,fun _ _ => terminalRun_linux e⟩
  intro room o fromPt toPt q t hop h
  cases hop with
  | startup win => cases win
  | mode _ mac => cases mac
  | flag _ mac => cases mac
  | ioctl _ win => cases win
  | reset _ win => cases win
  | cleanup _ win => cases win
  | absent empty out => exact unavailable_linux e input grants h empty out
  | opened got out =>
    intro qs ys post tail
    apply socket_opened_linux e input grants h got out qs ys post
    intro v hv
    apply tail v
    simp only [acquiredAt,show platform .linuxArm = .linux by rfl,tuning]
    cases eq : w.address.family
    · exact ⟨got,by rw [eq,if_pos rfl];exact hv⟩
    · exact ⟨got,hv⟩
  | only fd v6 =>
    intro qs ys post tail
    apply only_linux (o := o) e grants input v6 h.2 qs ys post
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
    exact recv_linux (o := o) e grants input h.2 qs ys post (fun v hv => tail v ⟨h.1,hv⟩)
  | send fd =>
    intro qs ys post tail
    exact send_linux (o := o) e grants h.2.1 h.2.2 qs ys post (fun v hv => tail v ⟨h.1,hv⟩)
  | encode fd =>
    intro qs ys post tail
    exact encode_linux (o := o) (env := env) e input h.2 qs ys post (fun v hv => tail v ⟨h.1,hv⟩)
  | attach fd =>
    intro qs ys post tail
    apply attach_linux (o := o) e grants h.2 qs ys post
    intro v hv
    apply tail v
    split at hv
    · rename_i fail
      rw [if_pos fail];exact ⟨h.1,hv⟩
    · rename_i pass
      rw [if_neg pass];exact ⟨h.1,hv⟩
  | name fd =>
    intro qs ys post tail
    apply name_linux (o := o) e grants h.2 qs ys post
    rintro v ⟨hv,data⟩
    apply tail v
    split at hv
    · rename_i fail
      rw [if_pos fail];exact ⟨h.1,hv⟩
    · rename_i pass
      rw [if_neg pass];exact ⟨hv,data (Classical.byContradiction pass)⟩
  | publish fd => exact publish_linux (o := o) e input room h.1 h.2
  | copy fd => exact copy_linux (o := o) e h
  | close fd => exact retired_linux (o := o) e grants h.2 h.1

theorem linuxTotal : (model .linux).Total := by
  apply complete rfl
  intro l p s w env entry
  have e : Loaded .bind .linux l p s := entry.1
  exact ⟨e.geometry,_,linuxFlow e entry.2.1 entry.2.2⟩

end Quic.ShellUDP.Bind.ARM64.BindProof
