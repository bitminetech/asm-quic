import Proofs.QuicShellBindRISCV64Publish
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

open Quic.ShellBind (Outcome Report)

def points_linux (c : Layout) (p : Key) (s : RAMMachine) (w : Input) (env : Replies) :
    Point → RAMMachine → Prop
  | .socket,t => Positioned c p s t 68 emptyReport none
  | .only fd,t => env.socket = some fd ∧ Positioned c p s t 110 (started .linux) (some fd)
  | .recv fd,t => env.socket = some fd ∧
    Positioned c p s t (if w.address.family = .ipv4 then 110 else 146) (started .linux) (some fd)
  | .send fd,t => env.socket = some fd ∧ Positioned c p s t 170 (started .linux) (some fd) ∧
    intAt c t (optPtr .linuxRV p) = 4194304
  | .encode fd,t => env.socket = some fd ∧ Positioned c p s t 188 (started .linux) (some fd)
  | .attach fd,t => env.socket = some fd ∧ Encoded c p s w (started .linux) fd t
  | .name fd,t => env.socket = some fd ∧ Positioned c p s t 220 (started .linux) (some fd)
  | .publish fd,t => Positioned c p s t 248 (started .linux) (some fd) ∧
    Named c p w env t
  | .copy fd,t => CopyStart c p s t w env fd 278
  | .close fd,t => env.socket = some fd ∧ Positioned c p s t 306 (started .linux) (some fd)
  | .done o,t => terminal_linux c p s w env o t
  | _,_ => False

theorem linuxFlow (e : Loaded c l p s)
    (input : Inputs .linux ((model c).reader s) p w)
    (grants : ShellBind.Allowed .linux w env) :
    Flow (model c) p s w env (points_linux c p s w env) := by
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
    simp only [acquiredAt,show platform .linuxRV = .linux by rfl,tuning]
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

theorem linuxTotal (c : Layout) : (model c).Total := by
  apply complete rfl
  intro l p s w env entry
  have e : Loaded c l p s := entry.1
  exact ⟨e.geometry,_,linuxFlow e entry.2.1 entry.2.2⟩

theorem bind_linux_equal : LinuxExpected := fun c => (linuxTotal c).equal

end Quic.ShellUDP.Bind.RISCV64.BindProof
