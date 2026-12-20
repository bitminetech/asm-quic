import Proofs.QuicOnClientHelloARM64MatchFlagSites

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
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

def signatureMarkLog (b : Buffers) : List Event :=
  [⟨b.entry+1752,4,[]⟩,
   ⟨b.entry+1756,4,[]⟩]

theorem signatureMarkScope (e : Loaded l a) : Scoped os.profile a.b (signatureMarkLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1752)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1756)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem signatureMark (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 1752 cur xs q mark) :
    ∃ t, Route engine os.profile a.b c ((signatureMarkLog a.b).map Observation.step) s t ∧
      LoopAt a t 660 cur xs (Matcher.set q .signature) mark := by
  have v := h.scan
  have f := v.exit
  have p0 := f.pc
  have r0 := at_inst1752 (s := s) e f.frame f.live p0
  let u := inst1752 s
  have p1 : u.pc = a.b.entry + 1756 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1756 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (signatureMarkLog a.b) s (inst1756 u) := r0.append r1
  have pc : (inst1756 u).pc = a.b.entry + 660 := by
    change u.pc + (-1096) = _
    rw [p1,BitVec.add_assoc];rfl
  have flags : reg s 23 ||| 4 = indicators (Matcher.set q .signature) := by
    rw [v.flags,Matcher.flags .signature q];rfl
  exact ⟨_,.block path (signatureMarkScope e),⟨⟨⟨f.frame,f.live,pc,f.sp,f.ambient,f.bank⟩,v.outside,
    v.deferred,v.conn,v.limit,v.work,v.tls,v.base,v.key,v.group,flags,v.params⟩,
    h.input,h.cursor⟩⟩

def alpnMarkLog (b : Buffers) : List Event :=
  [⟨b.entry+1844,4,[]⟩,
   ⟨b.entry+1848,4,[]⟩]

theorem alpnMarkScope (e : Loaded l a) : Scoped os.profile a.b (alpnMarkLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1844)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1848)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem alpnMark (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 1844 cur xs q mark) :
    ∃ t, Route engine os.profile a.b c ((alpnMarkLog a.b).map Observation.step) s t ∧
      LoopAt a t 660 cur xs (Matcher.set q .alpn) mark := by
  have v := h.scan
  have f := v.exit
  have p0 := f.pc
  have r0 := at_inst1844 (s := s) e f.frame f.live p0
  let u := inst1844 s
  have p1 : u.pc = a.b.entry + 1848 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1848 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (alpnMarkLog a.b) s (inst1848 u) := r0.append r1
  have pc : (inst1848 u).pc = a.b.entry + 660 := by
    change u.pc + (-1188) = _
    rw [p1,BitVec.add_assoc];rfl
  have flags : reg s 23 ||| 8 = indicators (Matcher.set q .alpn) := by
    rw [v.flags,Matcher.flags .alpn q];rfl
  exact ⟨_,.block path (alpnMarkScope e),⟨⟨⟨f.frame,f.live,pc,f.sp,f.ambient,f.bank⟩,v.outside,
    v.deferred,v.conn,v.limit,v.work,v.tls,v.base,v.key,v.group,flags,v.params⟩,
    h.input,h.cursor⟩⟩

end Quic.OnClientHello.ARM64
