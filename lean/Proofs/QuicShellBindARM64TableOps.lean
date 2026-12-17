import Proofs.QuicShellBindARM64Put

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

open Quic.ShellBind (Report)
variable {rpt : Report}

theorem slotPointer (arg : Word) (w : Input) (room : w.sockets.length < 4) :
    arg + BitVec.ofNat 64 w.sockets.length * 40 + 16 =
      plus arg (rowBase w) := by
  have small : (BitVec.ofNat 64 w.sockets.length).toNat = w.sockets.length := Nat.mod_eq_of_lt (by omega)
  rw [indexAddr arg _ (by omega),small]
  rfl

structure CopyStart (os : OS) (p : Key) (s t : State) (w : Input)
    (env : Replies) (fd : Word) (loc : Nat) : Prop extends Stable os p s t where
  here : t.pc = plus p.entry loc
  ctx : reg t 19 = p.arg
  output : reg t 21 = p.list
  data : Named os p w env t.mem
  row : Bind.Recorded p ((model os).reader s) ((model os).reader t) w env fd

end Quic.ShellUDP.Bind.ARM64.BindProof
