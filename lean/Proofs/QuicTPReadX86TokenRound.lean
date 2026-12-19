import Proofs.QuicTPReadX86TokenStage
import Proofs.QuicTPReadTokenByte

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

open Quic.TPWrite.X86_64 (repeatStep emptyStep moveByte byteWrite)

structure ByteTokenAt (a : Invocation os) (s : Cpu) (cur last : Address)
    (wire v : Wire) (q : Pending) (i : Nat) : Prop where
  mark : MarkedAt a s 1054 cur wire q 2
  finish : wordAt (bytes s.mem) (cell os.profile a.b 24) = last
  src : s.regs.rsi = relativeAddress cur i
  dst : s.regs.rdi = relativeAddress (tokenBase os.profile a.b) i
  count : s.regs.rcx = BitVec.ofNat 64 (16-i)
  filled : TokenPrefix os.profile a.b (bytes s.mem) v i

def tokenByteLog (p : Profile) (b : Buffers) (cur : Address) (i : Nat) : List Event :=
  [⟨b.entry+1054,2,[(.read,relativeAddress cur i,1),(.write,relativeAddress (tokenBase p b) i,1)]⟩]

theorem tokenByteScope (e : Loaded l a) (seg : Segment a.b m cur last v) (sz : v.length = 16)
    (hi : i < v.length) : Scoped os.profile a.b (tokenByteLog os.profile a.b cur i) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1054) (by rw [size os];decide) (by decide) ?_) .empty
  intro x mem
  rcases List.mem_cons.mp mem with rfl|mem
  · exact seg.cidAccess hi
  exact singleAccess (x := (.write,relativeAddress (tokenBase os.profile a.b) i,1))
    (show writes os.profile a.b (relativeAddress (tokenBase os.profile a.b) i) 1 from
      .inr (g.tokenByte (i := i) (by omega)).2.1) _ mem

theorem tokenByteRound (e : Loaded l a) (c : Children Cpu)
    (seg : Segment a.b (bytes a.initial.mem) cur last v) (sz : v.length = 16)
    (fresh : 2 ∉ q.seen) (hi : i < 16) (h : ByteTokenAt a s cur last wire v q i) :
    ∃ t, Route engine os.profile a.b c ((tokenByteLog os.profile a.b cur i).map Observation.step) s t ∧
      ByteTokenAt a t cur last wire v q (i+1) := by
  have g := e.geometry
  have mark := h.mark
  have bound : i < v.length := by omega
  have here := mark.mem.words.segment g seg
  have data : s.mem.read s.regs.rsi = v[i].toBitVec := by
    rw [h.src,← (here.atIndex bound).2,
      show bytes s.mem (relativeAddress cur i).toNat = UInt8.ofBitVec (s.mem.read (relativeAddress cur i))
        from Quic.StreamAdvance.X86_64.bytes_address _ _]
  have nonzero : s.regs.rcx ≠ 0 := by
    rw [h.count,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    simp;omega
  let t := step moveByte s
  have eq := repeatStep s mark.live mark.df nonzero
  have store : t.mem = s.mem.write (relativeAddress (tokenBase os.profile a.b) i) v[i].toBitVec := by
    rw [← data,← h.dst];exact congrArg Cpu.mem eq
  have hit := (g.tokenByte (i := i) hi).1
  have access := Quic.StreamFree.Registered.submem g.tokenWritable hit
  have f : Framed a t := by
    apply mark.frame.extend
    rw [store]
    intro x miss
    rw [byteRead,if_neg (show x ≠ relativeAddress (tokenBase os.profile a.b) i from
      fun same => miss (.inr (same.symm ▸ access)))]
  have apart : TokenFree os.profile ((0,mask (2::q.seen))::saved a.initial) := by
    intro j hj
    have base : stageOffset os.profile = 96 := by cases os <;> rfl
    simp [saved] at hj;omega
  obtain ⟨mem,pre,change⟩ := mark.mem.tokenByte (t := bytes t.mem) g fresh apart sz bound h.filled
    (by rw [store];exact byteWrite _ _ _)
  have endWord := change.kept g (d := 24) (g.frameWord (by cases os <;> decide) (by decide))
    (g.cellPos (by cases os <;> decide)) (by cases os <;> decide)
  have path : Path engine os.profile a.b (tokenByteLog os.profile a.b cur i) s t := by
    have r := wrapperAt e.geometry (size os _) 1054 moveByte
      (by decide +kernel) (Framed.text e mark.frame).wrapper mark.pc mark.live (by decide +kernel)
      (show step moveByte s = t from rfl) (.nil _)
    have nz : s.regs.rcx ≠ 0#64 := nonzero
    simpa [tokenByteLog,observe,moveByte,nz,h.src,h.dst,mark.pc] using r
  have next : MarkedAt a t 1054 cur wire q 2 := by
    refine ⟨f,?_,?_,?_,?_,?_,?_,?_,?_,?_,mem⟩ <;> unfold t <;> rw [eq]
    all_goals first | exact mark.live | exact mark.pc | exact mark.sp | exact mark.conn |
      exact mark.cursor | exact mark.stop | exact mark.stage | exact mark.df | exact mark.ambient
  refine ⟨t,.block path (tokenByteScope e seg sz bound),next,endWord.trans h.finish,?_,?_,?_,pre⟩
  · unfold t;rw [eq];change s.regs.rsi+1 = _
    rw [h.src,relativeAddress,relativeAddress,BitVec.add_assoc,BitVec.ofNat_add];rfl
  · unfold t;rw [eq];change s.regs.rdi+1 = _
    rw [h.dst,relativeAddress,relativeAddress,BitVec.add_assoc,BitVec.ofNat_add];rfl
  · unfold t;rw [eq];change s.regs.rcx-1 = _
    rw [h.count,show 16-i = 16-(i+1)+1 by omega,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _

end Quic.TPRead.X86_64
