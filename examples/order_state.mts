import { hoo, type InferTypes } from "../src/index.mts";

const OrderMachine = hoo(`
  enum OrderStatus {
    Created,
    Paid(amount: Nat),
    Shipped(amount: Nat, tracking: String),
    Cancelled,
  }

  fn canShip(s: OrderStatus) -> Bool {
    match s {
      case Created => false,
      case Paid(amt) => true,
      case Shipped(amt, trk) => false,
      case Cancelled => false,
    }
  }

  fn canCancel(s: OrderStatus) -> Bool {
    match s {
      case Created => true,
      case Paid(amt) => true,
      case Shipped(amt, trk) => false,
      case Cancelled => false,
    }
  }

  fn isShipped(s: OrderStatus) -> Bool {
    match s {
      case Created => false,
      case Paid(amt) => false,
      case Shipped(amt, trk) => true,
      case Cancelled => false,
    }
  }

  fn shipOrder(s: OrderStatus, tracking: String, prf: canShip(s)) -> OrderStatus {
    match s {
      case Created => OrderStatus.Cancelled,
      case Paid(amt) => OrderStatus.Shipped(amt, tracking),
      case Shipped(amt, trk) => OrderStatus.Shipped(amt, trk),
      case Cancelled => OrderStatus.Cancelled,
    }
  }

  fn cancelOrder(s: OrderStatus, prf: canCancel(s)) -> OrderStatus {
    OrderStatus.Cancelled
  }

  // Constructive proof by dependent pattern matching:
  // Unreachable states are discharged via absurd(prf), valid Paid state by refl!
  law ship_always_results_in_shipped(
    s: OrderStatus,
    tracking: String,
    prf: canShip(s)
  ) : isShipped(shipOrder(s, tracking, prf)) {
    match s {
      case Created => absurd(prf),
      case Paid(amt) => refl,
      case Shipped(amt, trk) => absurd(prf),
      case Cancelled => absurd(prf),
    }
  }

  law cancelled_is_not_shipped(
    s: OrderStatus,
    prf: canCancel(s)
  ) : isShipped(cancelOrder(s, prf)) == false {
    refl
  }
`);

type OrderStatus = InferTypes<typeof OrderMachine>["OrderStatus"];

const paid: OrderStatus = OrderMachine.OrderStatus.Paid(19900n);
const shipped = OrderMachine.shipOrder.try(paid, "SF-2026-8888");
console.log("Paid -> Shipped:", shipped);

if (shipped && shipped.tag === "Shipped") {
  console.log("Tracking:", shipped.tracking, "Amount:", shipped.amount);
}

const illegalShipFromCreated = OrderMachine.shipOrder.try(OrderMachine.OrderStatus.Created, "SF-000");
console.log("Created -> Shipped blocked by .try():", illegalShipFromCreated);
