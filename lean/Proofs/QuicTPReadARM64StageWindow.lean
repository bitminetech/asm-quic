import Proofs.QuicTPReadARM64Setup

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

def Retained (s t : Arm64.State) : Prop :=
  ∀ j : BitVec 5, 18 ≤ j.toNat → t.regs.read j = s.regs.read j

structure WindowAt (a : Invocation os) (k : ReadKind) (s t : Arm64.State)
    (cur last : Address) (wire : Wire) : Prop where
  frame : Framed a t
  live : t.status = .Running
  pc : t.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 60)
  sp : t.sp = a.b.fp os.profile
  slot : reg t 4 = a.b.slot os.profile
  ambient : t.vregs = s.vregs
  kept : Retained s t
  args : Arguments os.profile a.b (bytes s.mem) (bytes t.mem) cur last wire
  data : Stores t.mem.read8 (a.b.slot os.profile) (window wire)

def stageLog (k : ReadKind) (p : Profile) (b : Buffers) (cur : Address) (wire : Wire) :=
  testLog k b ++ capLog k p b ++
    copyLog (byteLog k p b cur) 0 (window wire).length

theorem stageLog_public (k : ReadKind) (p : Profile) (b : Buffers) (cur : Address) (x y : Wire)
    (eq : x.length = y.length) : stageLog k p b cur x = stageLog k p b cur y := by
  simp only [stageLog,copy_size,eq]

theorem stageWindow (k : ReadKind) (e : Loaded l a) (c : Children Arm64.State)
    (seg : Segment a.b (bytes s.mem) cur last wire) (ne : wire ≠ [])
    (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (readOffset k))
    (sp : s.sp = a.b.fp os.profile) (src : reg s 0 = cur) (bound : reg s 1 = last) :
    ∃ t, Route engine os.profile a.b c ((stageLog k os.profile a.b cur wire).map Observation.step) s t ∧
      WindowAt a k s t cur last wire := by
  have positive : wire.length ≠ 0 := by simpa using ne
  have check := testRange k e c seg f live pc src bound
  simp only [positive,if_false] at check
  let u := {read0 s with pc := a.b.entry + BitVec.ofNat 64 (readOffset k + 8)}
  obtain ⟨v,lead,h⟩ := setup (s := u) k e c seg f live rfl sp src bound
  obtain ⟨t,path,done,pos,data⟩ := copyWindow (k := k) e c
    (seg.transfer e.geometry h.args.change) ne h.frame h.live h.pc h.sp h.src h.slot h.len h.index
  have kept : Retained s t := by
    intro j hj
    rw [done.kept j (by bv_omega) (by bv_omega),h.kept j (by bv_omega) (by bv_omega) (by bv_omega)]
    rfl
  rw [show byteOffset k + 20 = readOffset k + 60 by cases k <;> rfl] at pos
  have args := h.args.copied e.geometry done.filled
  rw [stageLog,List.map_append,List.map_append]
  exact ⟨t,(check.append lead).append path,done.frame,done.live,pos,done.sp,done.slot,done.ambient.trans h.ambient,kept,args,data⟩

end Quic.TPRead.ARM64
