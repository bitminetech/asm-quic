import Proofs.QuicTPReadARM64IntegerSites

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

structure IntegerArgs (a : Invocation os) (s : Arm64.State) (key : Nat) (last : Address) : Prop where
  tag : reg s 24 = BitVec.ofNat 64 key
  finish : reg s 26 = last

theorem Payload.integerArgs (h : Payload a s cur id n) :
    IntegerArgs a s id.val (cur + BitVec.ofNat 64 n.val) := ⟨h.key,h.finish⟩

def integerMovesLog (b : Buffers) : List Event :=
  [⟨b.entry+432,4,[]⟩,
   ⟨b.entry+436,4,[]⟩]

theorem integerMovesScope (e : Loaded l a) : Scoped os.profile a.b (integerMovesLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 432)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 436)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem integerStart (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 432 cur wire q) (args : IntegerArgs a s key last) :
    ∃ t, Route engine os.profile a.b c ((integerMovesLog a.b).map Observation.step) s t ∧
      LoopAt a t 440 cur wire q ∧ IntegerArgs a t key last ∧ reg t 0 = cur ∧ reg t 1 = last := by
  let u := integerOp0 s
  let v := integerOp1 u
  have pc : u.pc = a.b.entry + 436 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have next : v.pc = a.b.entry + 440 := by
    change u.pc + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  have steps := (integerOpStep0 e h.frame h.live h.pc).append
    (integerOpStep1 (s := u) e h.frame h.live pc)
  have path : Path engine os.profile a.b (integerMovesLog a.b) s v := by
    exact steps
  exact ⟨v,.block path (integerMovesScope e),⟨h.frame,h.live,next,h.sp,h.conn,h.cursor,h.stop,
    h.seen,h.ambient,h.mem⟩,⟨args.tag,args.finish⟩,h.cursor,args.finish⟩

def integerInputLog (α : Type) (p : Profile) (b : Buffers) (cur : Address) (v : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  (integerMovesLog b).map Observation.step ++ windowLog α .integer p b cur v

theorem readInteger (e : Loaded l a) (z : DecoderGrant a) (rest : Children Arm64.State)
    (h : LoopAt a s 432 cur wire q) (args : IntegerArgs a s key last)
    (seg : Segment a.b (bytes a.initial.mem) cur last v) (ne : v ≠ []) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (integerInputLog rest.Log os.profile a.b cur v) s t ∧
      LoopAt a t 516 cur wire q ∧ reg t 0 = decodedStatus v ∧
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
    start.frame start.live start.pc start.sp src stop
  refine ⟨t,r.append path,start.back e back,back.status,⟨?_,?_⟩,⟨_,back.reply⟩,?_⟩
  · exact (back.kept 24 (by decide) (by decide) (by decide)).trans info.tag
  · exact (back.kept 26 (by decide) (by decide) (by decide)).trans info.finish
  · intro charge
    rw [integerInputLog,costAppend,costSteps]
    have len : (integerMovesLog a.b).length = 2 := rfl
    have := limit charge
    omega

end Quic.TPRead.ARM64
