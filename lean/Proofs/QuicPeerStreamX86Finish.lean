import Proofs.QuicPeerStreamX86Output

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {code offset : Address}

def publishLog (p : Buffers) : List Event :=
  [⟨p.entry + 217, 4, [(.write,p.output,8)]⟩,
   ⟨p.entry + 221, 4, [(.write,p.output + 8,8)]⟩,
   ⟨p.entry + 225, 2, []⟩]

theorem Publish.write (e : Loaded load a) (c : Publish a m s code offset) :
    ∃ t, Runs a (publishLog (buffers a)) s t ∧ Epilogue a m t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 227 ∧ t.regs.rax = 0 ∧
      bytes t.mem =
        Quic.StreamFree.Registered.written
          (Quic.StreamFree.Registered.written (bytes s.mem) a.b.output code)
          (a.b.output+8) offset := by
  obtain ⟨lo,hi,pos,align⟩ := e.geometry.answerWords
  have p57 := c.base.atPC (off := 217) c.pc
  have r57 := site57 e p57
  let u := op49894500 s
  have store : u.mem = s.mem.writeSize .q a.b.output code := by
    unfold u op49894500
    rw [c.error,c.output,show a.b.output + 0 = a.b.output by bv_omega]
  obtain ⟨f1,h1⟩ := store_answer e c.base.frame lo store
  have m1 := c.base.store e lo f1 h1 ⟨rfl,rfl,rfl⟩
  have p58 : At a u 221 := by
    refine ⟨?_,c.base.live,f1⟩
    change s.rip+4 = _
    rw [p57.pc,BitVec.add_assoc]; rfl
  have r58 := site58 e p58
  let v := op49894d08 u
  have ptr : u.regs.r13 = a.b.output := c.output
  have store2 : v.mem = u.mem.writeSize .q (a.b.output+8) offset := by
    change u.mem.writeSize .q (u.regs.r13+8) s.regs.rcx = _
    rw [ptr,c.offsetEq]
  obtain ⟨f2,h2⟩ := store_answer e f1 hi store2
  have m2 := m1.store e hi f2 h2 ⟨rfl,rfl,rfl⟩
  have p59 : At a v 225 := by
    refine ⟨?_,c.base.live,f2⟩
    change u.rip+4 = _
    rw [p58.pc,BitVec.add_assoc]; rfl
  have r59 := site59 e p59
  let t := op31c0 v
  refine ⟨t,?_,⟨f2,m2.view,m2.spill,m2.live,m2.ambient,m2.sp⟩,?_,rfl,?_⟩
  · have run := (r57.append r58).append r59
    simp only [observe,p57.pc,p58.pc,p59.pc,List.cons_append,List.nil_append,Ea.addr,Ea.offset,
      Regs.get,Size.bytes,c.output,ptr,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => by bv_omega] at run
    exact run
  · change v.rip+2 = _
    rw [p59.pc,BitVec.add_assoc]; rfl
  · rw [h1] at h2; exact h2

theorem Publish.finish (e : Loaded load a) (c : Publish a m s code offset) :
    ∃ t, Runs a (publishLog (buffers a) ++ exitLog (buffers a)) s t ∧ Done 0 a m t ∧
      wordAt (bytes t.mem) a.b.output = code ∧
      wordAt (bytes t.mem) (a.b.output+8) = offset := by
  obtain ⟨u,run,h,pc,status,mem⟩ := c.write e
  obtain ⟨t,ret,done,same⟩ := restore_exit e h pc status
  refine ⟨t,run.append ret,done,?_⟩
  rw [same,mem,wordWritten,wordPreserved _ _ _ a.b.output,wordWritten]
  · exact ⟨rfl,rfl⟩
  · exact .inr (Nat.le_of_eq e.geometry.answerWords.2.2.1.symm)

end Quic.PeerStream.X86_64
