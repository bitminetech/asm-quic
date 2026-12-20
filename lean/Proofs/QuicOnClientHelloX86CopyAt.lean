import Proofs.QuicOnClientHelloMatcher
import Proofs.QuicOnClientHelloX86KeyOffers

namespace Quic.OnClientHello.X86_64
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
variable {q : Offers} {mark cur : Address} {payload xs : Wire} {i : Nat}

theorem localBank {m t : Bytes} (change : LocalChange os.profile a.b m t)
    (h : Saved os.profile a.b m (saved a.initial)) :
    Saved os.profile a.b t (saved a.initial) := by
  constructor
  intro i v mem
  have fit : i + 8 ≤ frame os.profile ∧ (i + 8 ≤ decoderOffset os.profile ∨ decoderEnd os.profile ≤ i) := by
    simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
      cases os <;> decide
  rw [change.word i fit.1 fit.2,h.value i v mem]

structure Staging (a : Invocation os) (s : Cpu) (off : Nat) (cur : Address) (payload xs : Wire)
    (q : Offers) (mark : Address) (i : Nat) : Prop where
  loop : LoopAt a s off (endOf cur payload) xs q mark
  input : Span a.b (bytes s.mem) cur (payload ++ xs)
  size : payload.length ≤ 4080
  count : wordAt (bytes s.mem) (slot os.profile a.b 0) = BitVec.ofNat 64 payload.length
  copied : Copied a.b (bytes s.mem) payload i

def copyPC : Matcher → Nat
  | .signature => 2154
  | .alpn => 2236

structure CopyAt (k : Matcher) (a : Invocation os) (s : Cpu) (cur : Address) (payload xs : Wire)
    (q : Offers) (mark : Address) (i : Nat) : Prop where
  stage : Staging a s (copyPC k) cur payload xs q mark i
  src : s.regs.rsi = plus cur i
  dst : s.regs.rdi = plus a.b.stage i
  left : s.regs.rcx = BitVec.ofNat 64 (payload.length - i)

theorem loopChange {t : Cpu} {off next : Nat} (e : Loaded l a)
    (h : LoopAt a s off cur xs q mark)
    (change : LocalChange os.profile a.b (bytes s.mem) (bytes t.mem))
    (frame : Framed a t) (live : t.ms = none)
    (pc : t.rip = a.b.entry + BitVec.ofNat 64 next)
    (ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s)
    (sp : t.regs.rsp = s.regs.rsp) (conn : t.regs.rbx = s.regs.rbx)
    (cursor : t.regs.r12 = s.regs.r12) (limit : t.regs.r13 = s.regs.r13) (work : t.regs.r14 = s.regs.r14)
    (tls : t.regs.rbp = s.regs.rbp) (base : t.regs.r15 = s.regs.r15) :
    LoopAt a t next cur xs q mark := by
  have g := h.scan
  have f := g.exit
  have bank := localBank change f.bank
  refine ⟨⟨⟨frame,live,pc,sp.trans f.sp,ambient.trans f.ambient,bank⟩,g.outside.trans change.kept,
    g.deferred.preserved e.geometry change.kept,conn.trans g.conn,limit.trans g.limit,
    work.trans g.work,tls.trans g.tls,base.trans g.base,?_,?_,?_,(congrArg Prod.fst ambient).trans g.direction,?_⟩,
    h.input.preserved e.geometry change.kept,cursor.trans h.cursor⟩
  · rw [change.word 8 (by cases os <;> decide) (by cases os <;> decide)]
    exact g.key
  · rw [change.word 24 (by cases os <;> decide) (by cases os <;> decide)]
    exact g.group
  · rw [change.word 0 (by cases os <;> decide) (by cases os <;> decide)]
    exact g.flags
  · intro data eq
    rw [change.word 80 (by cases os <;> decide) (by cases os <;> decide),
      change.word 88 (by cases os <;> decide) (by cases os <;> decide)]
    exact g.params _ eq

end Quic.OnClientHello.X86_64
