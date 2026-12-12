import Expected.QuicIdleResetARM64

namespace Quic.IdleReset.ARM64

open Arm64
open Quic.PTOPeriodUncapped (apart extent connectionSize smoothOffset varianceOffset delayOffset countOffset)
open Quic.PTOPeriodUncapped.ARM64 (addr ptr)

def localOffset : Word := 0x910
def peerOffset : Word := 0x7f8
def idleOffset : Word := 0x908
def pingOffset : Word := 0x928

def frameBase (s : State) : Word := s.sp - 64
def ptoBase (base : Word) : Word := base - 800
def resume (base : Word) : Word := addr base 27

def inputs (s : State) : Inputs :=
  let conn := ptr s 0
  ⟨s.mem.read64 (conn + localOffset), s.mem.read64 (conn + peerOffset),
   s.mem.read64 (ptr s 1), s.mem.read64 (ptr s 2),
   s.mem.read64 (conn + smoothOffset), s.mem.read64 (conn + varianceOffset),
   s.mem.read64 (conn + delayOffset), s.mem.read64 (conn + countOffset)⟩

def ptoInputs (i : Inputs) : Quic.PTOPeriodUncapped.PublicWords :=
  ⟨2, i.smoothUs, i.varianceUs, i.ackDelayUs, i.ptoCount⟩

structure Entry (base : Word) (s : State) : Prop where
  image : HasImage base s.mem
  ptoImage : Quic.PTOPeriodUncapped.ARM64.HasImage (ptoBase base) s.mem
  pc : s.pc = base
  live : s.status = .Running
  alignedStack : s.sp.toNat % 16 = 0
  stackLarge : 64 ≤ s.sp.toNat
  alignedReturn : (ptr s 30).toNat % 4 = 0
  connExtent : extent (ptr s 0) connectionSize
  clockExtent : extent (ptr s 1) 8
  keepExtent : extent (ptr s 2) 8
  connClock : apart (ptr s 0) connectionSize (ptr s 1) 8
  connKeep : apart (ptr s 0) connectionSize (ptr s 2) 8
  clockKeep : apart (ptr s 1) 8 (ptr s 2) 8
  connStack : apart (ptr s 0) connectionSize (frameBase s) 64
  clockStack : apart (ptr s 1) 8 (frameBase s) 64
  keepStack : apart (ptr s 2) 8 (frameBase s) 64
  codeStack : apart base (4 * words.length) (frameBase s) 64
  ptoStack : apart (ptoBase base) (4 * Quic.PTOPeriodUncapped.ARM64.words.length) (frameBase s) 64
  codeConn : apart base (4 * words.length) (ptr s 0) connectionSize
  ptoConn : apart (ptoBase base) (4 * Quic.PTOPeriodUncapped.ARM64.words.length) (ptr s 0) connectionSize
  clockRead : s.mem.canRead (ptr s 1) 8 = true
  keepRead : s.mem.canRead (ptr s 2) 8 = true
  connRead : ∀ off ∈ [localOffset, peerOffset, varianceOffset, smoothOffset, delayOffset, countOffset],
    s.mem.canRead (ptr s 0 + off) 8 = true
  connWrite : ∀ off ∈ [idleOffset, pingOffset], s.mem.canWrite (ptr s 0 + off) 8 = true
  stackRead : ∀ i : Fin 8, s.mem.canRead (frameBase s + BitVec.ofNat 64 (8*i.val)) 8 = true
  stackWrite : ∀ i : Fin 8, s.mem.canWrite (frameBase s + BitVec.ofNat 64 (8*i.val)) 8 = true

def saveWords (s : State) : List (Word × Word) :=
  let f := frameBase s
  [(f, ptr s 29), (f+8, ptr s 30), (f+16, ptr s 0), (f+24, ptr s 1), (f+32, ptr s 2)]

def storeWords (m : Memory) (stores : List (Word × Word)) : Memory :=
  stores.foldl (fun mem (a, v) => mem.write64 a v) m

def saveTrace (base : Word) (s : State) : List Event :=
  let f := frameBase s
  [(addr base 0, [], [(f, 16)]), plain base 1, (addr base 2, [], [(f+16, 16)]),
   (addr base 3, [], [(f+32, 8)]), (addr base 4, [(ptr s 0 + localOffset, 8)], []),
   (addr base 5, [(ptr s 0 + peerOffset, 8)], [])]

def SaveExpected : Prop :=
  ∀ base s, Entry base s →
    ∃ t, Fetched (program base) s (saveTrace base s) t ∧
      t.pc = addr base 6 ∧ t.status = .Running ∧ t.sp = frameBase s ∧
      t.mem = storeWords s.mem (saveWords s) ∧
      ptr t 9 = (inputs s).localUs ∧ ptr t 10 = (inputs s).peerMs ∧ ptr t 29 = frameBase s ∧
      (∀ i, i ≠ 9 → i ≠ 10 → i ≠ 29 → ptr t i = ptr s i)

end Quic.IdleReset.ARM64
