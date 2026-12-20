import Proofs.QuicOnClientHelloMatcher
import Proofs.QuicOnClientHelloARM64KeyOffers

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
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

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {payload xs : Wire} {i : Nat}

theorem localBank {m t : Bytes} (change : LocalChange os.profile a.b m t)
    (h : Saved os.profile a.b m (saved a.initial)) :
    Saved os.profile a.b t (saved a.initial) := by
  constructor
  intro i v mem
  have fit : i + 8 ≤ frame os.profile ∧ (i + 8 ≤ decoderOffset os.profile ∨ decoderEnd os.profile ≤ i) := by
    simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
      cases os <;> decide
  rw [change.word i fit.1 fit.2,h.value i v mem]

structure Staging (a : Invocation os) (s : Arm64.State) (off : Nat) (cur : Address) (payload xs : Wire)
    (q : Offers) (mark : Address) (i : Nat) : Prop where
  loop : LoopAt a s off (endOf cur payload) xs q mark
  input : Span a.b (bytes s.mem) cur (payload ++ xs)
  size : payload.length ≤ 4080
  count : wordAt (bytes s.mem) (slot os.profile a.b 0) = BitVec.ofNat 64 payload.length
  copied : Copied a.b (bytes s.mem) payload i

def copyPC : Matcher → Nat
  | .signature => 1708
  | .alpn => 1800

structure CopyAt (k : Matcher) (a : Invocation os) (s : Arm64.State) (cur : Address) (payload xs : Wire)
    (q : Offers) (mark : Address) (i : Nat) : Prop where
  stage : Staging a s (copyPC k) cur payload xs q mark i
  src : reg s 0 = plus cur i
  dst : reg s 11 = plus a.b.stage i
  left : reg s 9 = BitVec.ofNat 64 (payload.length - i)
  base : reg s 10 = a.b.stage

theorem loopChange {t : Arm64.State} {off next : Nat} (e : Loaded l a)
    (h : LoopAt a s off cur xs q mark)
    (change : LocalChange os.profile a.b (bytes s.mem) (bytes t.mem))
    (frame : Framed a t) (live : t.status = .Running)
    (pc : t.pc = a.b.entry + BitVec.ofNat 64 next)
    (ambient : t.vregs = s.vregs) (sp : t.sp = s.sp)
    (keep : ∀ j : BitVec 5, j ∈ [18,19,20,21,22,23,24,26,27,28] → reg t j = reg s j) :
    LoopAt a t next cur xs q mark := by
  have g := h.scan
  have f := g.exit
  have bank := localBank change f.bank
  refine ⟨⟨⟨frame,live,pc,sp.trans f.sp,⟨ambient.trans f.ambient.1,
    (keep 18 (by decide)).trans f.ambient.2⟩,bank⟩,g.outside.trans change.kept,
    g.deferred.preserved e.geometry change.kept,(keep 19 (by decide)).trans g.conn,
    (keep 22 (by decide)).trans g.limit,(keep 28 (by decide)).trans g.work,
    (keep 20 (by decide)).trans g.tls,(keep 27 (by decide)).trans g.base,
    (keep 24 (by decide)).trans g.key,(keep 26 (by decide)).trans g.group,
    (keep 23 (by decide)).trans g.flags,?_⟩,h.input.preserved e.geometry change.kept,
    (keep 21 (by decide)).trans h.cursor⟩
  intro data eq
  rw [change.word 40 (by cases os <;> decide) (by cases os <;> decide),change.word 48 (by cases os <;> decide) (by cases os <;> decide)]
  exact g.params _ eq

end Quic.OnClientHello.ARM64
