import Proofs.QuicStreamTellX86ActionRun
import Proofs.QuicStreamTellX86RoomReady
import Proofs.QuicStreamTellActionData
import Expected.QuicStreamTellX86ActionImage

namespace Quic.StreamTell.X86_64
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered (subvalid submem subinside)
open Quic.TPWrite.X86_64 (read_word)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamAdvance.X86_64 (bytes_address MemoryFrame)
open X86

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {i : Fin 5} {s : Cpu}
    {kind : Address} {count n : Nat}

structure AtAction (a : Invocation os) (s : Cpu) (i : Fin 5) : Prop where
  frame : Framed a s
  live : s.ms = none
  pc : s.rip = a.b.child .action
  actions : s.regs.rdi = a.b.actions
  request : s.regs.rsi = cell os.profile a.b (actionArg os.profile)
  out : s.regs.rdx = cell os.profile a.b (actionOut os.profile)
  sp : s.regs.rsp = childSP os.profile a.b
  link : s.mem.readSize .q s.regs.rsp = continuation (a.calls (actionSite os.profile i))
  df : s.flags.df = false

theorem actionBase (e : Loaded l a) (i : Fin 5) :
    (actionLoad os (a.calls (actionSite os.profile i))).actualEntry = a.b.child .action := by
  have h := (e.located.action i).symm
  cases os <;> exact h

theorem actionTarget (os : OS) (l : Load os.profile) :
    Action.Registered.continuation (actionLoad os l) = continuation l := by cases os <;> rfl

theorem AtAction.words (_k : AtAction a s i) (g : Geometry os.profile a.b)
    (data : ActionData os.profile a.b (bytes s.mem) kind count n) :
    (s.mem.readSize .q a.b.actions).toNat = a.b.capacity ∧
    s.mem.readSize .q (Action.Registered.address a.b.actions 8) = 24 ∧
    (s.mem.readSize .q (Action.Registered.address a.b.actions 16)).toNat = count ∧
    s.mem.readSize .q (cell os.profile a.b (actionArg os.profile)) = kind ∧
    (s.mem.readSize .q (Action.Registered.address (cell os.profile a.b (actionArg os.profile)) 8)).toNat = n := by
  have h0 : a.b.actions.toNat + 8 ≤ 2^64 :=
    subvalid g.list (by simpa using g.headerRead (d := 0) (by decide))
  have h8 : (a.b.actions + 8).toNat + 8 ≤ 2^64 := subvalid g.list (g.headerRead (d := 8) (by decide))
  have h16 : (a.b.actions + 16).toNat + 8 ≤ 2^64 := subvalid g.list (g.headerRead (d := 16) (by decide))
  have arg := subvalid g.stack (g.frameRead (argFits _) (by decide))
  have last : (cell os.profile a.b (actionArg os.profile)+8).toNat + 8 ≤ 2^64 :=
    subvalid arg (inside_offset (d := 8) arg (by exact Nat.le_refl 16) (by decide))
  change (cell os.profile a.b (actionArg os.profile)).toNat + 16 ≤ 2^64 at arg
  simp only [Action.Registered.address,show BitVec.ofNat 64 8 = 8 from rfl,show BitVec.ofNat 64 16 = 16 from rfl]
  rw [read_word _ _ h0,read_word _ _ h8,read_word _ _ h16,
    read_word _ _ (show (cell os.profile a.b (actionArg os.profile)).toNat + 8 ≤ 2^64 by omega),
    read_word _ _ last]
  exact ⟨data.size,data.offset,data.used,data.tag,data.length⟩

theorem AtAction.key (k : AtAction a s i) (e : Loaded l a)
    (data : ActionData os.profile a.b (bytes s.mem) kind count n) :
    Action.X86_64.key (os := actionOS os) (actionLoad os (a.calls (actionSite os.profile i))) (actionInput a s) =
      actionKey os.profile a.b a.calls i count n := by
  obtain ⟨_,_,used,_,length⟩ := k.words e.geometry data
  simp only [Action.X86_64.key,actionInput,actionKey,actionBase e,actionTarget,
    k.actions,k.request,k.out,k.sp,used,length]

end Quic.StreamTell.X86_64
