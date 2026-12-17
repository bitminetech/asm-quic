import Proofs.QuicShellBindX86Put

namespace Quic.ShellUDP.Bind.X86_64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}

open Quic.ShellBind (Report)
variable {rpt : Report}

theorem keepReturn (g : Geometry .bind (profile os) p)
    (fr : MemoryFrame (returnCell os p) m z) (h : Named os p w env m) :
    Named os p w env z ∧ Change p (readView m) (readView z) 0 0 ∧
    (readView z).word p.list = (readView m).word p.list := by
  refine ⟨namedFrame fr h ?_,tableChange fr ?_,congrArg some (MemoryFrame.read64 fr _ ?_)⟩
  · intro j hj hit
    have lower := (withinSelf (Nat.le_trans (addrRoom g).2 g.stackValid)
      (x := plus (addr (profile os) p) j) ⟨j,hj,rfl⟩).1
    change (encodeBuffers (profile os) p).output.toNat ≤ _ at lower
    rw [Bind.outputNat g] at lower
    have := (retBelow g hit).2
    omega
  · intro j hj _ hit
    exact g.apart _ (offset_in g.buffer
      (show inside (p.buffer .bind) p.arg 176 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hj) (retBelow g hit).1
  · intro j hj hit
    exact (g.listApart _ (offset_in g.part
      (show inside p.part p.list 40 from ⟨Nat.le_refl _,Nat.le_refl _⟩)
      (show j < 40 by omega))).1 (.inl (retBelow g hit).1)

theorem slotPointer (arg : Word) (w : Input) (room : w.sockets.length < 4) :
    arg + (Value.imulPair .q (BitVec.ofNat 64 w.sockets.length) 40).1 + 16 =
      plus arg (rowBase w) := by
  have small : (BitVec.ofNat 64 w.sockets.length).toNat = w.sockets.length := Nat.mod_eq_of_lt (by omega)
  rw [indexAddr arg _ (by omega),small]
  rfl

structure CopyStart (os : OS) (p : Key) (s t : Cpu) (w : Input)
    (env : Replies) (fd : Word) (loc : Nat) : Prop extends Stable os p s t where
  here : t.rip = plus p.entry loc
  ctx : t.regs.rbx = p.arg
  output : t.regs.r12 = p.list
  data : Named os p w env t.mem
  row : Bind.Recorded p ((model os).reader s) ((model os).reader t) w env fd

end Quic.ShellUDP.Bind.X86_64.BindProof
