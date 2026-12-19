import Proofs.QuicTPReadX86Arrival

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

def enterLog (k : ReadKind) (p : Profile) (b : Buffers) (cur : Address) (wire : Wire) :=
  stageLog k p b cur wire ++ passLog k b ++ invokeLog k p b

theorem enterLog_public (k : ReadKind) (p : Profile) (b : Buffers) (cur : Address) (x y : Wire)
    (eq : x.length = y.length) : enterLog k p b cur x = enterLog k p b cur y := by
  rw [enterLog,enterLog,stageLog_public k p b cur x y eq]

theorem enter (k : ReadKind) (e : Loaded l a) (c : Children Cpu)
    (seg : Segment a.b (bytes s.mem) cur last wire) (ne : wire ≠ [])
    (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k))
    (sp : s.regs.rsp = a.b.fp os.profile) (src : s.regs.rdi = cur) (bound : s.regs.rsi = last)
    (dest : canonical (a.b.child .varint) = true) :
    ∃ t, Route engine os.profile a.b c ((enterLog k os.profile a.b cur wire).map Observation.step) s t ∧
      Arrived a k s t cur last wire := by
  obtain ⟨u,first,copy⟩ := stageWindow k e c seg ne f live pc sp src bound
  obtain ⟨v,second,ready⟩ := pass e c copy
  obtain ⟨t,lastStep,arrived⟩ := arrive e c ready dest
  rw [enterLog,List.map_append,List.map_append]
  exact ⟨t,(first.append second).append lastStep,arrived⟩

variable {k : ReadKind} {origin : Cpu}

structure DecoderGrant (a : Invocation os) : Prop where
  code : (Region.mk (a.b.child .varint) Quic.Vget.X86_64.bytes.length).Valid
  apart : (a.b.stack os.profile).Disjoint ⟨a.b.child .varint,Quic.Vget.X86_64.bytes.length⟩
  canonicalCode : ∀ i < Quic.Vget.X86_64.bytes.length,
    canonical (relativeAddress (a.b.child .varint) i) = true
  image : ∀ s, Framed a s →
    Quic.Vget.X86_64.memoryImage (a.b.child .varint) s.mem = Quic.Vget.X86_64.bytes

theorem Arrived.entry (h : Arrived a k origin s cur last wire) (e : Loaded l a)
    (z : DecoderGrant a) (df : origin.flags.df = false) :
    Quic.Vget.X86_64.Entry (a.b.child .varint) s := by
  have bound : (Quic.Vget.X86_64.available s).toNat ≤ 8 := by
    rw [h.size,count_eq,copy_size];omega
  have ret : canonical (s.mem.readSize .q s.regs.rsp) = true := by
    rw [h.returning]
    exact (e.executable _ (e.geometry.site (d := callOffset k + 5) (by rw [Quic.TPRead.X86_64.size os];cases k <;> decide))).2
  have dir : s.flags.df = false := (congrArg Prod.fst h.ambient).trans df
  exact Decoder.entry e.geometry (by cases os <;> decide) h.pc h.live dir h.sp ret h.input
    h.capacity h.output bound (z.image _ h.frame) z.code z.apart z.canonicalCode
    (fun v ok => (e.writable v (.inr ok)).2)

end Quic.TPRead.X86_64
