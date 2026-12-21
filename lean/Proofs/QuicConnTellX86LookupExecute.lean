import Proofs.QuicConnTellX86LookupAdmit
import Expected.QuicConnTellX86LookupImage
import Proofs.QuicConnTellCalls
import Proofs.QuicConnTellX86Frame

namespace Quic.ConnTell.X86_64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamAt.Registered (TraceEvent)
open X86

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {s t u : Cpu}


variable {a : Invocation os} {es : StreamAtLog}

open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamAdvance.X86_64 (bytes_address)
open Quic.TPWrite.X86_64 (read_word)
open Quic.HeapFree.Registered (inside)

variable {idx : Nat}

def LookupSeen (a : Invocation os) (s t : Cpu) (es : StreamAtLog) : Prop :=
  StreamAtCall (a.calls (lookupSite os.profile)) s es t ∧
    (StreamAt.X86_64.registered (lookupOS os)).publicKey (lookupLoad (a.calls (lookupSite os.profile))) s =
      lookupKey os.profile a.b a.calls

theorem LookupSeen.pair {other : Invocation os} {u v : Cpu} {xs ys : StreamAtLog}
    (one : LookupSeen a s t xs) (two : LookupSeen other u v ys)
    (same : a.b = other.b) (links : a.calls = other.calls) : xs = ys := by
  obtain ⟨left,lkey⟩ := one
  obtain ⟨right,rkey⟩ := two
  exact lookupPaired left right same links lkey rkey

structure LookupReturn (a : Invocation os) (s t : Cpu)
    (idx : Nat) (es : StreamAtLog) : Prop where
  bound : es.length ≤ 8
  status : t.regs.rax = 0
  written : bytes t.mem = Quic.StreamFree.Registered.written (bytes s.mem)
    (scratchAt os.profile a.b 24) (StreamFree.word (a.b.layout.slot idx))
  frame : Framed a t
  pc : t.rip = continuation (a.calls (lookupSite os.profile))
  sp : t.regs.rsp = a.b.fp os.profile
  live : t.ms = none
  keep : StreamAt.X86_64.nonvolatile t = StreamAt.X86_64.nonvolatile s
  ambient : StreamAt.X86_64.ambient t = StreamAt.X86_64.ambient s

theorem AtLookup.execute (k : AtLookup a s) (e : Loaded l a) (z : LookupImage a)
    (data : LookupData os.profile a.b (bytes s.mem) idx) (rest : Children Cpu) :
    ∃ es t, Route engine os.profile a.b (lookupChildren a rest) [.nested .streamAt (.inl es)] s t ∧
      LookupReturn a s t idx es ∧ LookupSeen a s t es := by
  obtain ⟨log,t,run,_⟩ := lookupTotal (k.establishEntry e z data)
  have result := run.finish (lookupEqual os)
  have store := result.output.1
  change t.mem = s.mem.writeSize .q s.regs.rdx (StreamAt.X86_64.input s).word at store
  rw [k.input e.geometry data,StreamAt.Registered.Input.word] at store
  dsimp only at store
  rw [data.result,k.output] at store
  obtain ⟨frame,mem⟩ := store_at (t := t) e k.frame (.inr (.inr (e.geometry.frameWord (outputFit _) (by decide)))) store
  obtain ⟨pc,sp,live,keep,amb⟩ := result.abi
  have key := k.key e
  refine ⟨log,t,lookupNested e rest (congrArg some k.pc) run key,⟨result.bound,Option.some.inj result.status,mem,
    frame,pc.trans (lookupTarget _).symm,?_,live,keep,amb⟩,run,key⟩
  change t.regs.rsp = s.regs.rsp + 8 at sp
  rw [sp,k.sp,childSP,xstack]
  exact BitVec.sub_add_cancel _ _

end Quic.ConnTell.X86_64
