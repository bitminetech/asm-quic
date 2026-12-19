import Proofs.QuicTPReadX86IntegerSites

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

structure IntegerArgs (a : Invocation os) (s : Cpu) (key : Nat) (last : Address) : Prop where
  tag : wordAt (bytes s.mem) (cell os.profile a.b 8) = BitVec.ofNat 64 key
  finish : wordAt (bytes s.mem) (cell os.profile a.b 24) = last

theorem Payload.integerArgs (h : Payload a s cur id n) :
    IntegerArgs a s id.val (cur + BitVec.ofNat 64 n.val) := ⟨h.stored,h.finish⟩

def integerMovesLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+504,3,[]⟩,
   ⟨b.entry+507,5,[(.read,cell p b 24,8)]⟩]

theorem integerMovesScope (e : Loaded l a) : Scoped os.profile a.b (integerMovesLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 504)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 507)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 24,8))
      (show reads os.profile a.b (cell os.profile a.b 24) 8 from
        .inr (.inr (g.frameRead (d := 24) (by cases os <;> decide) (by decide)))))) ?_
  exact .empty

theorem integerStart (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 504 cur wire q) (args : IntegerArgs a s key last) :
    ∃ t, Route engine os.profile a.b c ((integerMovesLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t 512 cur wire q ∧ IntegerArgs a t key last ∧ t.regs.rdi = cur ∧ t.regs.rsi = last := by
  let u := integerOp0 s
  let v := integerOp1 u
  have pc : u.rip = a.b.entry + 507 := by
    change s.rip + 3 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have next : v.rip = a.b.entry + 512 := by
    change u.rip + 5 = _
    rw [pc,BitVec.add_assoc];rfl
  have steps := (integerOpStep0 e h.frame h.live h.pc).append
    (integerOpStep1 (s := u) e (h.frame.sameMem rfl) h.live pc)
  have path : Path engine os.profile a.b (integerMovesLog os.profile a.b) s v := by
    have sp : u.regs.rsp = a.b.fp os.profile := h.sp
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,h.pc,pc,sp,cell,integerMovesLog] using steps
  have bound : v.regs.rsi = last := by
    change s.mem.readSize .q (s.regs.rsp+24) = _
    rw [h.sp]
    change s.mem.readSize .q (cell os.profile a.b 24) = _
    rw [read_word _ _ (e.geometry.frameFit (d := 24) (by cases os <;> decide)),args.finish]
  exact ⟨v,.block path (integerMovesScope e),⟨h.frame.sameMem rfl,h.live,next,h.sp,h.conn,h.cursor,h.stop,
    h.stage,h.df,h.ambient,h.mem⟩,⟨args.tag,args.finish⟩,h.cursor,bound⟩

def integerInputLog (α : Type) (p : Profile) (b : Buffers) (cur : Address) (v : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  (integerMovesLog p b).map Observation.step ++ windowLog α .integer p b cur v

theorem readInteger (e : Loaded l a) (z : DecoderGrant a) (rest : Children Cpu)
    (h : LoopAt a s 504 cur wire q) (args : IntegerArgs a s key last)
    (seg : Segment a.b (bytes a.initial.mem) cur last v) (ne : v ≠ []) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (integerInputLog rest.Log os.profile a.b cur v) s t ∧
      LoopAt a t 590 cur wire q ∧ t.regs.rax = decodedStatus v ∧
      IntegerArgs a t key last ∧ (∃ m, Reply os.profile a.b m (bytes t.mem) cur last v) ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (integerInputLog rest.Log os.profile a.b cur v) ≤ 130 := by
  obtain ⟨u,r,start,info,src,stop⟩ := integerStart e (decodedChildren a rest) h args
  have current : Segment a.b (bytes u.mem) cur last v := by
    refine ⟨seg.lower,seg.upper,seg.size,?_⟩
    intro i hi
    have hit := Quic.HeapAlloc.Registered.offset_in e.geometry.input seg.inside_input hi
    have pos : (cur + BitVec.ofNat 64 i).toNat = cur.toNat + i := by
      have := seg.size
      exact Quic.Copy.address_toNat _ _ (by omega)
    rw [← pos,start.mem.words.input e.geometry hit,pos,seg.byte i hi]
  obtain ⟨t,path,back,limit⟩ := decodeWindow .integer e z rest current ne
    start.frame start.live start.pc start.sp src stop start.df
  refine ⟨t,r.append path,start.back e back,back.status,⟨?_,?_⟩,⟨_,back.reply⟩,?_⟩
  · rw [back.reply.args.change.word e.geometry (by cases os <;> decide),info.tag]
  · rw [back.reply.args.change.word e.geometry (by cases os <;> decide),info.finish]
  · intro charge
    rw [integerInputLog,costAppend,costSteps]
    have len : (integerMovesLog os.profile a.b).length = 2 := rfl
    have := limit charge
    omega

end Quic.TPRead.X86_64
