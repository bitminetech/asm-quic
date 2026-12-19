import Expected.QuicTPIntRISCV64Baseline
import Expected.QuicTPWriteData
import Expected.QuicTPWriteRISCV64Platform
import Expected.QuicTPWriteGrants

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView)
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer model)

def integerCode (b : Buffers) : Region := ⟨b.child .integer,368⟩
def widthCode (b : Buffers) : Region := ⟨TPInt.RISCV64.callTarget (b.child .integer) 0,48⟩
def writerCode (b : Buffers) : Region := ⟨TPInt.RISCV64.callTarget (b.child .integer) 1,84⟩

def exec (a : Invocation) (v : Address) : Prop :=
  (a.b.code .linuxRV).Contains v ∨ (integerCode a.b).Contains v ∨
    (widthCode a.b).Contains v ∨ (writerCode a.b).Contains v

/-- Read the live argument words. Only the leaf interpreter lengths and the
    return address parameterize the nested first-return transition. -/
def arguments (a : Invocation) (s : RAMMachine) (r : Address) : Address :=
  mappedBytes (mapping a s) r 8

def widthArgument (v : Address) : Address :=
  if h : v.toNat < 2^62 then (TPInt.widthWord (UInt64.ofBitVec v) h).toBitVec else 0

def writerArgument (key value : Address) (i : Fin 3) : Address :=
  if i = 0 then key else if i = 1 then widthArgument value else value

structure Schedule (a : Invocation) (s : RAMMachine) (p : TPInt.RISCV64.CallPlan) : Prop where
  target : p.target = reg s .x1
  value : Vlen.RISCV64.value p.width = arguments a s (reg s .x11)
  data : ∀ i, Vput.RISCV64.value (p.stage i).leaf =
    writerArgument (arguments a s (reg s .x10)) (arguments a s (reg s .x11)) i
  capacity : ∀ i, Vput.RISCV64.available (p.stage i).leaf = 8

def runs (a : Invocation) (s t : RAMMachine) : Prop :=
  ∃ p, Schedule a s p ∧ TPInt.RISCV64.Returned (a.b.child .integer) p s t

abbrev CallLog := model.Trace
def charge (log : CallLog) : Nat := model.count log

def children (a : Invocation) : Children RAMMachine where
  Log := CallLog
  run _ := runs a
  witness _ s t es := ∃ (k : Fin 6) (c : TPInt.RISCV64.RegisteredTarget.Call),
    c.s = s ∧ c.load.base = a.b.child .integer ∧ c.load.slide = a.caller.slide ∧
    c.load.edge.site = (a.calls k).linkedCall ∧ c.load.ret = continuation (a.calls k) ∧
    c.phys = a.physical ∧ c.lease = loan .linuxRV a.b (exec a) ∧
    TPInt.Registered.Witness model c t es

end Quic.TPWrite.RISCV64
