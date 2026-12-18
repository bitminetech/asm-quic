import Proofs.QuicOnStreamWriteARM64Extend

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def chainLog (b : Buffers) (x : Input) :=
  inspectLog b x ++ (if x.tail = 0 then attachLog b x else extendLog b x) ++ publishLog b x

theorem join_chain (e : Loaded load a) (q : QueueFields a.b a.x)
    (c : Control a (copyArena a) s) (live : Active a s) (off : reg s 21 = BitVec.ofNat 64 a.x.chunk)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 192) :
    ∃ t, Runs a (chainLog a.b a.x) s t ∧ Scoped os.profile a.b (chainLog a.b a.x) ∧
      Control a (queuedArena a) t ∧ t.pc = (buffers a).entry + BitVec.ofNat 64 264 := by
  obtain ⟨u,test,f,_,next,tail,offset,ptr,amt⟩ := inspect_tail rfl e q c live off pc
  have active : Active a u := ⟨ptr,amt⟩
  have isZero : BitVec.ofNat 64 a.x.tail = 0 ↔ a.x.tail = 0 := by
    constructor
    · intro eq
      have z := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt q.tailBound] at z
      exact z
    · intro eq;rw [eq];rfl
  have join :
      ∃ v, Runs a (if a.x.tail = 0 then attachLog a.b a.x else extendLog a.b a.x) u v ∧
        Scoped os.profile a.b (if a.x.tail = 0 then attachLog a.b a.x else extendLog a.b a.x) ∧
        Control a (linkedArena a) v ∧ v.pc = (buffers a).entry + BitVec.ofNat 64 224 ∧ Active a v ∧
        reg v 21 = BitVec.ofNat 64 a.x.chunk := by
    by_cases empty : a.x.tail = 0
    · rw [if_pos (isZero.mpr empty)] at next
      rw [if_pos empty]
      obtain ⟨v,path,endState⟩ := attach e q f active offset next empty
      exact ⟨v,path,attach_scope e q,endState⟩
    · rw [if_neg (fun eq => empty (isZero.mp eq))] at next
      rw [if_neg empty]
      obtain ⟨v,path,endState⟩ := extend_tail e q f active offset next tail empty
      exact ⟨v,path,extend_scope e q empty,endState⟩
  obtain ⟨v,run,ok,g,atJoin,regs,value⟩ := join
  obtain ⟨t,update,done⟩ := publish e q g regs value atJoin
  exact ⟨t,(test.append run).append update,
    ((inspect_scope e q).append ok).append (publish_scope e q),done⟩

def successLog (a : Invocation os) :=
  enqueueLog a ++ (chainLog a.b a.x).map Observation.step

theorem append_chunk (e : Loaded load a) (c : Control a (allocatedArena a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 156) (live : Active a s)
    (value : reg s 0 = BitVec.ofNat 64 a.x.chunk) (room : Space a.x)
    (nz : a.x.offset ≠ 0) (fits : a.x.Fits) (more : 0 < a.x.count) :
    ∃ t, Route engine os.profile a.b (children a) (successLog a) s t ∧
      (copyEvents a).length ≤ 7 * a.x.count + 9 ∧ Control a (queuedArena a) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 264 := by
  have q := e.input.queueFields e.geometry nz room fits
  obtain ⟨u,run,len,f,regs,offset,next⟩ := enqueue e c pc live value room more
  obtain ⟨t,path,ok,done⟩ := join_chain e q f regs offset next
  exact ⟨t,run.append (.block path ok),len,done⟩

end Quic.OnStreamWrite.ARM64
