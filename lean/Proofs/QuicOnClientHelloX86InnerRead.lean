import Proofs.QuicOnClientHelloX86InnerBounds

namespace Quic.OnClientHello.X86_64.Inner
open X86
open Quic.Baseline Quic.OnClientHello.Registered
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

open Quic.TPRead (Wire)
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

def shortFieldLog (k : InnerField) (p : Profile) (b : Buffers) :=
  boundsLog k b ++ decodeRejectLog p b

theorem shortField (k : InnerField) (e : Loaded l a) (c : Children Cpu)
    (h : FieldAt a s (guardOffset k) cur last q mark)
    (input : Window a.b (bytes s.mem) cur last xs ys) (short : xs.length < 2) :
    ∃ t, Route engine os.profile a.b c ((shortFieldLog k os.profile a.b).map Observation.step) s t ∧
      Rejected a t malformed := by
  obtain ⟨u,run,atError,_⟩ := bounds k e c h input
  rw [if_pos short] at atError
  obtain ⟨t,err,reject⟩ := decodeReject e c atError.scan.exit atError.scan.outside
  rw [shortFieldLog,List.map_append]
  exact ⟨_,run.append err,reject⟩

def safeLog (k : InnerField) (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  (boundsLog k b).map Observation.step ++ fieldLog k.reader p b cur α

def afterField (k : InnerField) := wordOffset k.reader + 80

structure ValueAt (a : Invocation os) (s : Cpu) (off : Nat) (cur last : Address)
    (xs ys : Wire) (q : Offers) (mark : Address) (n : Nat) : Prop where
  scan : ScanAt a s off q mark
  input : Window a.b (bytes s.mem) cur last xs ys
  next : s.regs.rax = cur
  value : s.regs.rdx = BitVec.ofNat 64 n
  bound : n < 65536
  limit : s.regs.r12 = last

theorem safeField (k : InnerField) (e : Loaded l a) (z : DecoderImage a) (rest : Children Cpu)
    (h : FieldAt a s (guardOffset k) cur last q mark)
    (input : Window a.b (bytes s.mem) cur last (hi::lo::xs) ys)
    (limit : s.regs.r12 = last)
    (read : Rd16.reference 2 hi lo = some n) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (safeLog k os.profile a.b cur rest.Log) s t ∧
      ValueAt a t (afterField k) (cur+2) last xs ys q mark n ∧
      (wordAt (bytes s.mem) (cell os.profile a.b 16) = last → wordAt (bytes t.mem) (cell os.profile a.b 16) = last) ∧
      ∀ tag, TagAt a s tag → TagAt a t tag := by
  obtain ⟨u,check,start,mem,outer⟩ := bounds k e (decodedChildren a rest) h input
  rw [if_neg (by simp)] at start
  have live : Window a.b (bytes u.mem) cur last (hi::lo::xs) ys := by rw [mem];exact input
  have f := start.scan.exit
  obtain ⟨t,run,r⟩ := readField k.reader e z rest f.frame f.live f.sp f.pc start.start start.scan.direction
    (show Span a.b (bytes u.mem) cur (hi::lo::(xs ++ ys)) from live.span) read
  have bound : n < 65536 := by
    have data : OnEE.word (hi::lo::xs) = some (n,xs) := by simp [OnEE.word,read]
    obtain ⟨_,_,_,_,bound⟩ := word_read data
    exact bound
  refine ⟨_,check.append run,⟨r.scan e start.scan,live.moveWord e.geometry r.reply.changed,r.next,r.result,bound,?_⟩,?_,?_⟩
  · exact (r.kept .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (outer.trans limit)
  · intro prior
    rw [r.reply.changed.word 16 (by cases os <;> decide) (by cases os <;> decide),mem]
    exact prior
  intro tag prior
  unfold TagAt
  rw [r.reply.changed.word 72 (by cases os <;> decide) (by cases os <;> decide),mem]
  exact prior

end Quic.OnClientHello.X86_64.Inner
