import Proofs.QuicConnTellARM64ConnAdmit
import Expected.QuicConnTellARM64ConnImage
import Proofs.QuicConnTellCalls
import Proofs.QuicConnTellARM64Frame

namespace Quic.ConnTell.ARM64
variable {closing : Bool}
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.ConnHandle.Registered (TraceEvent)
open Arm64

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {s t u : Arm64.State}


variable {a : Invocation os} {out : Address} {es : ConnHandleLog}

open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamAdvance.ARM64 (bytes_address MemoryFrame)
open Quic.TPWrite.ARM64 (read_word)
open Quic.HeapFree.Registered (inside)

variable {q : Request}

def ConnSeen (closing : Bool) (a : Invocation os) (out : Address) (s t : Arm64.State) (es : ConnHandleLog) : Prop :=
  ConnHandleCall (a.calls (connSite os.profile closing)) s es t ∧
    (ConnHandle.ARM64.registered (connOS os)).publicKey (connLoad (a.calls (connSite os.profile closing))) s =
      connKey os.profile closing a.b a.calls out

theorem ConnSeen.pair {other : Invocation os} {u v : Arm64.State} {xs ys : ConnHandleLog}
    (one : ConnSeen closing a out s t xs) (two : ConnSeen closing other out u v ys)
    (same : a.b = other.b) (links : a.calls = other.calls) : xs = ys := by
  obtain ⟨left,lkey⟩ := one
  obtain ⟨right,rkey⟩ := two
  exact connPaired (output := out) left right same links lkey rkey

structure ConnReturn (closing : Bool) (a : Invocation os) (s t : Arm64.State) (out : Address)
    (q : Request) (es : ConnHandleLog) : Prop where
  bound : es.length ≤ 13
  status : t.readReg64 .x0 = 0
  written : bytes t.mem = Quic.StreamFree.Registered.written (bytes s.mem)
    out q.connection
  frame : Framed a t
  pc : t.pc = continuation (a.calls (connSite os.profile closing))
  sp : t.sp = s.sp
  live : t.status = .Running
  ambient : ConnHandle.ARM64.ambient t = ConnHandle.ARM64.ambient s
  keep : ∀ j : BitVec 5, j ≠ 0 → j ≠ 5 → j ≠ 6 → j ≠ 7 → j ≠ 8 → t.regs.read j = s.regs.read j

theorem AtConn.execute (k : AtConn closing a s out) (e : Loaded l a) (z : ConnImage a)
    (data : HandleData a.b (bytes s.mem) q) (rest : Children Arm64.State) :
    ∃ es t, Route engine os.profile a.b (connChildren a rest) [.nested .connHandle (.inl es)] s t ∧
      ConnReturn closing a s t out q es ∧ ConnSeen closing a out s t es := by
  obtain ⟨log,t,run,_⟩ := connTotal (k.establishEntry e z data)
  have result := run.finish (connEqual os)
  have store := result.output.1
  change t.mem = s.mem.write64 (ConnHandle.ARM64.outputPtr s) (ConnHandle.ARM64.input s).word at store
  rw [k.input e.geometry data,ConnHandle.Registered.Input.word] at store
  dsimp only at store
  rw [data.connValue,k.output] at store
  obtain ⟨frame,mem⟩ := store_at (t := t) e k.frame (.inr (.inl k.dst)) store
  obtain ⟨pc,sp,live,keep,amb⟩ := result.abi
  have key := k.key e
  refine ⟨log,t,connNested e rest (congrArg some k.pc) run key,⟨result.bound,Option.some.inj result.status,mem,
    frame,pc.trans (connTarget _).symm,sp,live,amb,keep⟩,run,key⟩

end Quic.ConnTell.ARM64
