import Proofs.QuicConnTellX86ConnAdmit
import Expected.QuicConnTellX86ConnImage
import Proofs.QuicConnTellCalls
import Proofs.QuicConnTellX86Frame

namespace Quic.ConnTell.X86_64
variable {closing : Bool}
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.ConnHandle.Registered (TraceEvent)
open X86

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {s t u : Cpu}


variable {a : Invocation os} {out : Address} {es : ConnHandleLog}

open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamAdvance.X86_64 (bytes_address)
open Quic.TPWrite.X86_64 (read_word)
open Quic.HeapFree.Registered (inside)

variable {q : Request}

def ConnSeen (closing : Bool) (a : Invocation os) (out : Address) (s t : Cpu) (es : ConnHandleLog) : Prop :=
  ConnHandleCall (a.calls (connSite os.profile closing)) s es t ∧
    (ConnHandle.X86_64.registered (connOS os)).publicKey (connLoad (a.calls (connSite os.profile closing))) s =
      connKey os.profile closing a.b a.calls out

theorem ConnSeen.pair {other : Invocation os} {u v : Cpu} {xs ys : ConnHandleLog}
    (one : ConnSeen closing a out s t xs) (two : ConnSeen closing other out u v ys)
    (same : a.b = other.b) (links : a.calls = other.calls) : xs = ys := by
  obtain ⟨left,lkey⟩ := one
  obtain ⟨right,rkey⟩ := two
  exact connPaired (output := out) left right same links lkey rkey

structure ConnReturn (closing : Bool) (a : Invocation os) (s t : Cpu) (out : Address)
    (q : Request) (es : ConnHandleLog) : Prop where
  bound : es.length ≤ 13
  status : t.regs.rax = 0
  written : bytes t.mem = Quic.StreamFree.Registered.written (bytes s.mem)
    out q.connection
  frame : Framed a t
  pc : t.rip = continuation (a.calls (connSite os.profile closing))
  sp : t.regs.rsp = a.b.fp os.profile
  live : t.ms = none
  keep : ConnHandle.X86_64.nonvolatile t = ConnHandle.X86_64.nonvolatile s
  ambient : ConnHandle.X86_64.ambient t = ConnHandle.X86_64.ambient s

theorem AtConn.execute (k : AtConn closing a s out) (e : Loaded l a) (z : ConnImage a)
    (data : HandleData a.b (bytes s.mem) q) (rest : Children Cpu) :
    ∃ es t, Route engine os.profile a.b (connChildren a rest) [.nested .connHandle (.inl es)] s t ∧
      ConnReturn closing a s t out q es ∧ ConnSeen closing a out s t es := by
  obtain ⟨log,t,run,_⟩ := connTotal (k.establishEntry e z data)
  have result := run.finish (connEqual os)
  have store := result.output.1
  change t.mem = s.mem.writeSize .q s.regs.rdx (ConnHandle.X86_64.input s).word at store
  rw [k.input e.geometry data,ConnHandle.Registered.Input.word] at store
  dsimp only at store
  rw [data.connValue,k.output] at store
  obtain ⟨frame,mem⟩ := store_at (t := t) e k.frame (.inr (.inl k.dst)) store
  obtain ⟨pc,sp,live,keep,amb⟩ := result.abi
  have key := k.key e
  refine ⟨log,t,connNested e rest (congrArg some k.pc) run key,⟨result.bound,Option.some.inj result.status,mem,
    frame,pc.trans (connTarget _).symm,?_,live,keep,amb⟩,run,key⟩
  change t.regs.rsp = s.regs.rsp + 8 at sp
  rw [sp,k.sp,childSP,xstack]
  exact BitVec.sub_add_cancel _ _

end Quic.ConnTell.X86_64
